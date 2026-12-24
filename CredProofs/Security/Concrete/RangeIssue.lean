import CredProofs.Security.Concrete.RangeMarkers
import CredProofs.Security.Concrete.RangeCharge

/-! App. E.C. The issuer always performs two independent signing requests. Only successful responses enter the ordered log. The signing stop precedes the nonce and keeps its markers. -/
namespace CredProofs.Security.Concrete.RangeIssue
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangeWallet Concrete.RangeMarkers
open Lemmas.Probability.Rate Lemmas.Probability.Events

structure Holder where
  m : Values
  v : Frˣ

def request (w : Holder) : Row G := (w.v.val • s.H,w.m)
def eligible (w : Holder) := allowed s w.m ∧ numerator s (w.v.val • s.H) w.m ≠ 0

def matchPair (l r : Holder) := eligible s l ∧ eligible s r ∧ disclose l.m = disclose r.m

abbrev Sig (G : Type) := G × Fr
abbrev Replies (G : Type) := Option (Sig G) × Option (Sig G)
abbrev Result (G N D : Type) (d : Nat) := Option (N × Option (Marked G N D d))

structure View (G N D : Type) (d : Nat) where
  key : Frˣ
  requests : Row G × Row G
  replies : Replies G
  log : List (Row G × Sig G)
  initial : Prior G N D d
  result : Result G N D d

def markers (x : View G N D d) : Option Marker :=
  match x.result with
  | none => some (0,false)
  | some (_,none) => none
  | some (_,some z) => some z.2.2

def timeout (x : View G N D d) : Prop := markers x = none

variable (k : Frˣ) (l r : Holder) (nonce : Law N) (t : Prior G N D d) (side : Bool)
local notation "pk" => k.val • s.U

def line (w : Holder) (a : Option (Sig G)) :=
  (a.map (Prod.mk (request s w))).toList

def showAt (a : Replies G) (z : Result G N D d) : View G N D d :=
  ⟨k,(request s l,request s r),a,line s l a.1 ++ line s r a.2,t,z⟩

def take (x y : Sig G) (n : N) : Law (Marked G N D d) :=
  if side then live s k r.m r.v y n t else live s k l.m l.v x n t

abbrev Program (G N D : Type) (d : Nat) :=
  Sig G → Sig G → N → Law (Option (Marked G N D d))

def genuine : Program G N D d :=
  fun x y n => some <$> take s k l r t side x y n

def empty (issuer : G) (disc : Pair) : Program G N D d :=
  fun _ _ n => some <$> fresh s issuer disc n

def capped (issuer : G) (disc : Pair) (b : Finset Word) (i : Nat) : Program G N D d :=
  fun _ _ n => limited s t issuer disc n b i

def after (p : Program G N D d) (a : Replies G) : Law (View G N D d) :=
  match a with
  | (some x,some y) => do
    let n ← nonce
    (fun z => showAt s k l r t a (some (n,z))) <$> p x y n
  | _ => pure (showAt s k l r t a none)

theorem refusal (p : Program G N D d) (a : Replies G)
    (stop : a.1 = none ∨ a.2 = none) :
    after s k l r nonce t p a = pure (showAt s k l r t a none) ∧
    markers (showAt s k l r t a none) = some (0,false) := by
  rcases a with ⟨_|x,_|y⟩ <;> first | exact ⟨rfl,rfl⟩ | simp at stop

theorem timed_out (a : Replies G) (n : N) :
    markers (showAt s k l r t a (some (n,none))) = none := rfl

variable [DecidableEq G]
def sign (w : Holder) := issue s k.val (request s w)

def responses : Law (Replies G) := do
  let a ← sign s k l
  let b ← sign s k r
  return (a,b)

def run (p : Program G N D d) := responses s k l r >>= after s k l r nonce t p

def both (a : Replies G) := a.1.isSome ∧ a.2.isSome

local notation "u₀" => 1 - (scalarOrder : Cost)⁻¹

theorem single (w : Holder) (ok : eligible s w) :
    probability (sign s k w) (fun z => z.isSome) = (u₀) := by
  have one := Security.Honest.Guards.rate _ (atoms Fr) (-k.val)
  rw [order] at one
  refine Eq.trans ?_ one
  unfold sign issue
  apply decide_at
  intro e _ y h
  have no := ok.2
  dsimp only [request] at h
  simp only [no,false_or] at h
  split at h
  · rename_i eq
    rw [eq_of_mem_support_pure _ h]
    simp [eq_neg_of_add_eq_zero_right eq]
  · rename_i ne
    rw [eq_of_mem_support_pure _ h]
    exact iff_of_true rfl (fun he => ne (by rw [he,add_neg_cancel]))

theorem both_rate (ok : matchPair s l r) :
    probability (responses s k l r) both = (u₀)^2 := by
  unfold responses
  rw [pow_two,← single s k l ok.1]
  refine Eq.trans (contingent _ _ _ (fun z => z.isSome) (u₀) ?_) ?_
  · intro a _
    cases a with
    | none => simp [probability,both,fee]
    | some x =>
      rw [fee_true (show (some x).isSome = true from rfl),one_mul]
      refine Eq.trans ?_ (single s k r ok.2.1)
      apply decide_at
      intro b _ z hz
      rw [eq_of_mem_support_pure _ hz]
      simp [both]
  · rw [single s k l ok.1]

theorem supported (a : Replies G) (h : possible (responses s k l r) a) :
    possible (sign s k l) a.1 ∧ possible (sign s k r) a.2 := by
  simp only [responses,possible,mem_support_bind_iff,mem_support_pure_iff] at h
  obtain ⟨x,hx,y,hy,rfl⟩ := h
  exact ⟨hx,hy⟩
end

end CredProofs.Security.Concrete.RangeIssue
