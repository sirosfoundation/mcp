import CredProofs.Security.Concrete.ReplayKit
import CredProofs.Security.Concrete.Footprint

/-! App. D.C–D. Sample the issuer once, then answer paid signing requests and reads in their actual order. Only the public key and replies reach the client. -/
namespace CredProofs.Security.Concrete.IssuePrefix
open OracleComp ENNReal Schemes Primitives

open Model Concrete.ReplayKit Schemes.Honest
noncomputable section
variable {A I R S T N P E K C : Type} {q m : Nat}

structure Source (K I R C : Type) where
  keys : Law K
  publish : K → I
  sign : K → R → Law (Option C)

structure Store (A R : Type) where
  table : Table A Word
  rows : List R
  reads : Nat
  calls : Nat

def start : Store A R := ⟨fun _ => none,[],0,0⟩

abbrev Reply (C : Type) := Option (Word ⊕ Option C)
structure Plan (A I R C S : Type) where
  depth : Nat
  run : I → Law (CredProofs.Client (A ⊕ R) (Reply C) S depth)

variable (f : Ready A I R N P E m) (src : Source K I R C) (k : K) (u s : Nat)

/-- Oracle handler. The signing capability is all the caller can invoke.
    The client receives replies, while the handler owns the store. -/
def query (sign : R → Law (Option C)) (u s : Nat) (t : Store A R) : A ⊕ R → Law (Reply C × Store A R)
  | .inl a => do
    if t.reads < u then
      let z ← (oracle A).step t.table a
      return (some (.inl z.1),{t with table := z.2, reads := t.reads+1})
    else return (none,t)
  | .inr r => do
    if t.calls < s then
      let sig ← sign r
      let rows := if sig.isSome then t.rows ++ [r] else t.rows
      return (some (.inr sig),{t with rows := rows, calls := t.calls+1})
    else return (none,t)

def step (t : Store A R) := query (src.sign k) u s t

def honest : Prop := ∀ j r c, possible (src.sign j r) (some c) → f.port.issued (src.publish j) r

def invariant (t : Store A R) : Prop :=
  t.reads ≤ u ∧ t.calls ≤ s ∧ t.rows.length ≤ t.calls ∧
  Replay.cover t.reads (fun a => (t.table a).isSome) ∧
  ∀ r ∈ t.rows, f.port.issued (src.publish k) r

theorem init : invariant f src k u s start := by
  refine ⟨Nat.zero_le _,Nat.zero_le _,le_rfl,⟨[],le_rfl,?_⟩,?_⟩
  · intro a h; contradiction
  · simp [start]

theorem next (valid : honest f src) (t : Store A R) (ht : invariant f src k u s t)
    (action : A ⊕ R) (z : Reply C × Store A R) (hz : possible (step src k u s t action) z) :
    invariant f src k u s z.2 := by
  obtain ⟨rd,sg,len,cover,all⟩ := ht
  cases action with
  | inl a =>
    rw [possible,step,query] at hz
    split at hz
    next room =>
      rw [mem_support_bind_iff] at hz
      obtain ⟨⟨w,new⟩,seen,hz⟩ := hz
      rw [eq_of_mem_support_pure _ hz]
      refine ⟨room,sg,len,?_,all⟩
      obtain ⟨xs,size,on⟩ := cover
      refine ⟨a :: xs,Nat.succ_le_succ size,?_⟩
      intro i hi
      by_cases same : i = a
      · exact List.mem_cons.mpr (.inl same)
      refine List.mem_cons.mpr (.inr (on i ?_))
      change (t.table i).isSome = true
      rw [← Footprint.unaffected (oracle A) i a w seen same]
      exact hi
    next =>
      rw [eq_of_mem_support_pure _ hz]
      exact ⟨rd,sg,len,cover,all⟩
  | inr r =>
    rw [possible,step,query] at hz
    split at hz
    next room =>
      rw [mem_support_bind_iff] at hz
      obtain ⟨sig,seen,hz⟩ := hz
      rw [eq_of_mem_support_pure _ hz]
      cases sig with
      | none => exact ⟨rd,room,len.trans (Nat.le_succ _),cover,all⟩
      | some sig =>
        refine ⟨rd,room,?_,cover,?_⟩
        · change (t.rows ++ [r]).length ≤ t.calls + 1
          simpa using len
        · intro l hl
          rcases List.mem_append.mp hl with old|here
          · exact all l old
          · cases List.mem_singleton.mp here
            exact valid k _ sig seen
    next =>
      rw [eq_of_mem_support_pure _ hz]
      exact ⟨rd,sg,len,cover,all⟩

theorem run (valid : honest f src) (j : Nat) (t : Store A R)
    (strategy : Law (CredProofs.Client (A ⊕ R) (Reply C) S j))
    (ht : invariant f src k u s t) (z : S × Store A R)
    (hz : possible (interact (step src k u s) j t strategy) z) :
    invariant f src k u s z.2 := by
  induction j generalizing t with
  | zero =>
    have base (v : Law S) (h : possible ((fun y => (y,t)) <$> v) z) :
        invariant f src k u s z.2 := by
      rw [possible,support_map] at h
      obtain ⟨_,_,rfl⟩ := h
      exact ht
    exact base strategy hz
  | succ j ih =>
    rw [possible,interact,mem_support_bind_iff] at hz
    obtain ⟨a,_,seen⟩ := hz
    cases a with
    | inl v => rw [eq_of_mem_support_pure _ seen]; exact ht
    | inr request =>
      simp only [mem_support_bind_iff] at seen
      obtain ⟨⟨answer,state⟩,paid,rest⟩ := seen
      exact ih state (request.2 answer) (next f src k u s valid t ht request.1 _ paid) rest

variable (b : Plan A I R C S)

/-- The state returned with the client result is for the surrounding game.
    Only the key image and the charged replies go into the strategy. -/
def client (pk : I) (sign : R → Law (Option C)) (u s : Nat) (plan : Plan A I R C S) :=
  interact (query sign u s) plan.depth (start (A := A)) (plan.run pk)

def process := client (src.publish k) (src.sign k) u s b

theorem funded (valid : honest f src) (z : S × Store A R)
    (hz : possible (process src k u s b) z) :
    z.2.reads ≤ u ∧ z.2.calls ≤ s ∧ z.2.rows.length ≤ z.2.calls := by
  have ok := run f src k u s valid _ _ _ (init _ _ _ _ _) z hz
  exact ⟨ok.1,ok.2.1,ok.2.2.1⟩

def first : Law (Phase A Word I S R) := do
  let j ← src.keys
  let z ← process src j u s b
  return ⟨src.publish j,z.1,z.2.table,z.2.rows⟩

theorem prior (valid : honest f src) : ReplayKit.prior f (first src u s b) u := by
  intro z hz
  simp only [possible,first,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨j,_,r,paid,rfl⟩ := hz
  obtain ⟨rd,_,_,⟨xs,size,on⟩,all⟩ :=
    run f src j u s valid _ _ _ (init _ _ _ _ _) r paid
  exact ⟨⟨xs,size.trans rd,on⟩,all⟩

end

end CredProofs.Security.Concrete.IssuePrefix
