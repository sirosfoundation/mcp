import CredProofs.Applied.SinglePaid

/-! §VII.B. All real reservations carry a returned signature. Earlier disclosures extend the successful ledger. -/
namespace CredProofs.Applied.SingleLive
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)
open Theory.Oracle Security.Issuer Security.Issuer.Stage Security.Issuer.Single Security.Issuer.Views
open Service
abbrev Legal (j : J x k) : Prop :=
  ∀ q ∈ j.entitled, game.issued (x.publish k) (x.row q)

def ok (j : J x k) : Prop :=
  (∀ i, LiveCells.valid (x.service k) (j.cells i)) ∧ j.stopped = false ∧ Legal x k j ∧
  j.reads ≤ b.reads ∧ History.trace x p b r k j.reads j.displays j.table j.visits

def turnOk (j : J x k) (a : (x.service k).Action) : Prop :=
  ∀ z, possible ((x.service k).step (p.limits b) none j a) z → ok x p b r k z.2
variable {j : J x k} (hj : ok x p b r k j) (policy : x.policy p b) (hk : possible x.keys k)

include policy hk in
theorem legally (L : Legal x k j) (q : (x.service k).Request) (good : (x.service k).admitted q = true)
    (a : (x.service k).Credential) (issued : possible (x.issue k q) (some a)) :
    ∀ q' ∈ j.entitled ++ [q], game.issued (x.publish k) (x.row q') := by
  intro q' h
  rcases List.mem_append.mp h with old|new
  · exact L _ old
  · rw [List.mem_singleton.mp new]
    exact policy.2.2.2.2 k hk q good a issued

include hj in
theorem put (i : Fin (x.service k).slots) (v : (x.service k).Slot)
    (h : LiveCells.valid (x.service k) v) :
    ∀ j', LiveCells.valid (x.service k) (Function.update j.cells i v j') := by
  intro j'
  by_cases eq : j' = i
  · simpa [eq] using h
  · simpa [Function.update_of_ne eq] using hj.1 j'

include hj policy hk in
theorem direct (q : (x.service k).Request) : turnOk x p b r k j (.direct q) := by
  intro z hz
  simp only [possible,step] at hz
  split at hz
  · rw [eq_of_mem_support_pure _ hz]
    exact hj
  split at hz
  · rw [eq_of_mem_support_pure _ hz]
    exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2⟩
  rename_i ha
  have good : (x.service k).admitted q = true := by simpa using ha
  simp only [sign,bind_assoc,pure_bind] at hz
  erw [mem_support_bind_iff] at hz
  obtain ⟨_|a,issued,hz⟩ := hz <;> rw [eq_of_mem_support_pure _ hz]
  · exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2⟩
  · exact ⟨hj.1,hj.2.1,legally x p b k policy hk hj.2.2.1 q good a issued,hj.2.2.2⟩

include hj in
theorem reserve (i : Fin (x.service k).slots) (m : (x.service k).Input) :
    turnOk x p b r k j (.reserve i m) := by
  intro z hz
  have fail := put x p b r k hj i .failed trivial
  change possible ((x.service k).reserve none j i m) z at hz
  unfold possible Service.reserve at hz
  split at hz
  · erw [mem_support_bind_iff] at hz
    obtain ⟨⟨q,y⟩,hm,hz⟩ := hz
    cases ha : (x.service k).admitted q
    · simp [ha] at hz
      subst z
      exact ⟨fail,hj.2.1,hj.2.2.1,hj.2.2.2⟩
    · simp only [ha,Bool.not_true,Bool.false_eq_true,↓reduceIte,sign,bind_assoc,pure_bind] at hz
      erw [mem_support_bind_iff] at hz
      obtain ⟨_|a,hv,hz⟩ := hz <;> rw [eq_of_mem_support_pure _ hz]
      · exact ⟨fail,hj.2.1,hj.2.2.1,hj.2.2.2⟩
      · have h := put x p b r k hj i (.live q y (some a)) ⟨⟨m,hm⟩,ha,a,rfl,hv⟩
        exact ⟨h,hj.2.1,hj.2.2.1,hj.2.2.2⟩
  · rw [eq_of_mem_support_pure _ hz]
    exact hj

include hj policy hk in
theorem release (i : Fin (x.service k).slots) : turnOk x p b r k j (.corrupt i) := by
  intro z hz
  change possible ((x.service k).release (p.limits b) j i) z at hz
  unfold possible Service.release at hz
  split at hz
  · rw [eq_of_mem_support_pure _ hz]
    exact hj
  · rename_i q y a hc
    have auth := hj.1 i
    rw [hc,LiveCells.valid] at auth
    obtain ⟨_,ad,w,rfl,hv⟩ := auth
    split at hz
    · rw [eq_of_mem_support_pure _ hz]
      exact hj
    · simp at hz
      subst z
      exact ⟨put x p b r k hj i (.disclosed y w) trivial,hj.2.1,
        legally x p b k policy hk hj.2.2.1 q ad w hv,hj.2.2.2⟩
  · rw [eq_of_mem_support_pure _ hz]
    exact hj

include hj in
theorem read (a : A) : turnOk x p b r k j (.read a) := by
  intro z hz
  simp only [possible,step] at hz
  split at hz
  · rw [eq_of_mem_support_pure _ hz]
    exact hj
  rename_i limit
  erw [mem_support_bind_iff] at hz
  obtain ⟨⟨w,t⟩,hv,hz⟩ := hz
  rw [eq_of_mem_support_pure _ hz]
  exact ⟨hj.1,hj.2.1,hj.2.2.1,Nat.lt_of_not_ge limit,History.step x p b r k hj.2.2.2.2 a w t hv⟩

theorem prior (first : p ≠ Profile.multiple) : b.reads = p.prior b := by
  rcases p with ⟨_|_,_|_⟩ <;> first | rfl | exact False.elim (first rfl)

include hj hk in
theorem display (first : p ≠ Profile.multiple) (showing : x.shows p b r)
    (i : Fin (x.service k).slots) (n : (x.service k).Nonce) : turnOk x p b r k j (.display i n) := by
  intro z hz
  simp only [possible,step] at hz
  split at hz
  · rw [eq_of_mem_support_pure _ hz]
    exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2⟩
  rename_i bound
  have room := Nat.lt_of_not_ge bound
  split at hz
  · rename_i q h a hc
    have auth := hj.1 i
    rw [hc,LiveCells.valid] at auth
    obtain ⟨⟨m,hm⟩,ad,w,rfl,hv⟩ := auth
    erw [mem_support_bind_iff] at hz
    obtain ⟨⟨y,t⟩,hs,hz⟩ := hz
    rw [eq_of_mem_support_pure _ hz]
    have enrolled : x.enrolled p q h := by
      simp only [Installation.enrolled,first,↓reduceIte]; exact ⟨m,hm⟩
    exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,History.display x p b r k showing hk
      hj.2.2.2.2 (hj.2.2.2.1.trans_eq (prior p b first)) room q h enrolled ad w hv n y t hs⟩
  · rw [eq_of_mem_support_pure _ hz]
    exact ⟨hj.1,hj.2.1,hj.2.2.1,hj.2.2.2.1,History.skipped x p b r k hj.2.2.2.2 room⟩

end

end CredProofs.Applied.SingleLive
