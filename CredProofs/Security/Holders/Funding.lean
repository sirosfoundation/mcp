import CredProofs.Security.Holders.Batch

/-! App. D.E. Bound a delayed atomic release, including a partial series of successful calls ending in refusal. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Security.Holders.Funding
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Multiple Schemes.Roster
open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W Q X : Type} {o : Oracle A W}
  (s : Service o) (p : Port s Q) (live : Access s) (b : Counts)
  (judge : Q → (Fin 4 → W) → Bool) (sim : s.Simulation)
open Batch
def inactive (u : Bank s) : Prop :=
  (∀ i q a, u.live i = some (q,a) → live.allowed q = true ∧ a = none) ∧
  ∀ xs, u.cached = some xs → ∃ ys, xs = saved s ys

def pending (xs : List (Item s)) := ∀ y ∈ xs, live.allowed y.2.1 = true ∧ y.2.2 = none

def within (z : State s p) : Prop :=
  z.journal.direct ≤ b.direct ∧ z.journal.corrupt ≤ b.corrupt ∧ z.checks ≤ b.verify ∧
  z.journal.calls ≤ z.journal.direct + z.journal.corrupt ∧
  z.journal.successes = z.journal.entitled ∧ ∀ u, inactive s live (z.accounts u)
def ending (z : State s p) : Prop :=
  if z.journal.stopped then z.journal.calls ≤ b.direct + b.corrupt ∧ z.checks ≤ b.verify
  else within s p live b z

theorem ready {a : Bank s} (ok : inactive s live a) :
    pending s live (roster s a) := by
  intro y hy
  obtain ⟨i,_,h⟩ := List.mem_filterMap.mp hy
  cases e : a.live i with
  | none => simp [e] at h
  | some q =>
    rw [e,Option.map_some,Option.some.injEq] at h
    subst y
    exact ok.1 _ _ _ e

theorem batch (xs : List (Item s)) (ok : pending s live xs)
    (j : s.Journal) (run : j.stopped = false)
    (out : Option (List (Signed s))) (t : s.Journal)
    (h : possible (fill s live j xs) (out,t)) :
    t.calls ≤ j.calls + xs.length ∧
    (out = none → t.stopped = true) ∧
    ∀ ys, out = some ys → ys.length = xs.length ∧
      t = {j with calls := j.calls + xs.length, successes := j.successes ++ ys.map (fun v : Signed s => v.2.1)} := by
  induction xs generalizing j out t with
  | nil =>
    simp [possible,fill] at h
    obtain ⟨rfl,rfl⟩ := h
    simp
  | cons u us ih =>
    rcases u with ⟨i,q,a⟩
    have empty : a = none := (ok _ List.mem_cons_self).2
    subst a
    have later : pending s live us := fun v hv => ok _ (List.mem_cons_of_mem _ hv)
    simp only [possible,fill,call,bind_assoc,pure_bind] at h
    erw [mem_support_bind_iff] at h
    obtain ⟨_|y,_,h⟩ := h
    · simp at h
      obtain ⟨rfl,rfl⟩ := h
      simp
    · erw [mem_support_bind_iff] at h
      obtain ⟨⟨ys,w⟩,hw,h⟩ := h
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨le,stop,done⟩ := ih later {j with calls := j.calls+1, successes := j.successes ++ [q]} run ys _ hw
      refine ⟨?_,?_,?_⟩
      · simp only [List.length_cons]; dsimp at le; omega
      · simpa only [Option.map_eq_none_iff] using stop
      intro zs hz
      obtain ⟨as,rfl,rfl⟩ := Option.map_eq_some_iff.mp hz
      obtain ⟨len,eq⟩ := done as rfl
      refine ⟨by simp [len],?_⟩
      rw [eq]
      simp [List.append_assoc,Nat.add_right_comm]; omega
theorem replace {a : Bank s} {z : State s p} (hz : within s p live b z)
    (u : Fin p.holders) (ha : inactive s live a) :
    ∀ v, inactive s live (Function.update z.accounts u a v) := by
  intro v
  by_cases h : v = u
  · simpa only [h,Function.update_self] using ha
  · simpa only [Function.update_of_ne h] using hz.2.2.2.2.2 v

theorem done {z : State s p} (hz : within s p live b z) (run : z.journal.stopped = false)
    (u : Fin p.holders) (y : Response s p)
    (hy : possible (release s p live b z u) y) : ending s p live b y.2 := by
  have inv : ending s p live b z := by simp [ending,run,hz]
  have ok := hz.2.2.2.2.2 u
  cases key : (z.accounts u).key with
  | none =>
    rw [no_key s p live b z u key] at hy
    rw [eq_of_mem_support_pure _ hy]
    exact inv
  | some h =>
    cases cache : (z.accounts u).cached with
    | some xs =>
      obtain ⟨ys,he⟩ := ok.2 xs cache
      rw [he] at cache
      rw [cached s p live b z u h key ys cache] at hy
      rw [eq_of_mem_support_pure _ hy]
      exact inv
    | none =>
      by_cases room : (roster s (z.accounts u)).length ≤ b.corrupt - z.journal.corrupt
      · rw [granted s p live b z u h key cache room,possible,support_map] at hy
        obtain ⟨⟨ys,t⟩,ht,rfl⟩ := hy
        obtain ⟨le,stop,success⟩ := batch s live _ (ready s live ok) _ run ys t ht
        obtain ⟨d,c,v,f,rows,acc⟩ := hz
        have hs : within s p live b z := ⟨d,c,v,f,rows,acc⟩
        cases ys with
        | none =>
          simp only [ending,finish,stop rfl,↓reduceIte]
          exact ⟨by omega,v⟩
        | some ys =>
          obtain ⟨len,eq⟩ := success ys rfl
          subst t
          simp only [ending,finish,settle,charge,run,Bool.false_eq_true,↓reduceIte]
          refine ⟨d,by dsimp; omega,v,by dsimp; omega,?_,?_⟩
          · simp only [rows]
          · exact replace s p live b hs u (a := sealed s h ys)
              (by simp [inactive,sealed])
      · rw [denied s p live b z u h key cache (Nat.lt_of_not_ge room)] at hy
        rw [eq_of_mem_support_pure _ hy]
        exact inv

end

end CredProofs.Security.Holders.Funding
