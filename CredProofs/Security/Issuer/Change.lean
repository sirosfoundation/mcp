import CredProofs.Security.Issuer.Units
import CredProofs.Security.Honest.Guards

/-! §VII.B. Count exclusion once for the whole seven-coordinate draw and preserve arbitrary downstream sampling. -/
namespace CredProofs.Security.Issuer.Change
open OracleComp ENNReal Schemes Primitives

open Lemmas.Probability.Expectation Lemmas.Probability.Independent Lemmas.Probability.Rate
open Lemmas.Probability.OptionalProjection Lemmas.Probability.Distance Lemmas.Probability.Events
variable {F : Type} [Field F] [Fintype F] [Fintype Fˣ]

def valid (v : F × (Fin 6 → F)) := v.1 ≠ 0 ∧ ∀ i, v.2 i ≠ 0

omit [Fintype Fˣ] in
theorem eligible (full : Law F) (hu : uniform full) :
    probability (PS.unrestricted full) valid = (1 - (Fintype.card F : Cost)⁻¹)^7 := by
  let c : Cost := 1 - (Fintype.card F : Cost)⁻¹
  have v := each (n := 6) full (fun _ x => x ≠ 0) c (fun _ => Honest.Guards.rate full hu 0)
  rw [show (7 : Nat) = 6+1 from rfl,pow_succ']
  refine (contingent _ _ _ (fun x => x ≠ 0) (c^6) ?_).trans (by rw [Honest.Guards.rate _ hu])
  intro x _
  by_cases hx : x ≠ 0
  · rw [fee_true hx,one_mul]
    refine Eq.trans ?_ v
    apply decide_at
    intro y _ z hz
    rw [eq_of_mem_support_pure _ hz]
    exact and_iff_right hx
  · rw [fee_false hx,zero_mul]
    apply prEvent_eq_zero_of_forall_mem_support
    intro z hz
    simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact fun h => hx h.1

theorem subset (full : Law F) (unit : Law Fˣ) (hu : uniform full) (hv : uniform unit)
    (test : F × (Fin 6 → F) → Prop) :
    probability (PS.unrestricted full) (fun z => valid z ∧ test z) ≤
      probability (PS.key unit) test := by
  unfold PS.unrestricted PS.key
  rw [bind_probability,bind_probability]
  apply Units.restrict full unit hu hv
  · apply prEvent_eq_zero_of_forall_mem_support
    intro z hz
    simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact fun h => h.1.1 rfl
  · intro a
    refine le_trans ?_ ((Units.vector full unit hu hv 6 (fun y => test (a.val,y))).trans ?_)
    · apply le_of_eq
      apply decide_at
      intro y _ z hz
      rw [eq_of_mem_support_pure _ hz]
      simp only [valid,Ne,Units.ne_zero,not_false_eq_true,true_and]
    · refine le_of_eq (Eq.symm ?_)
      apply decide_at
      intro y _ z hz
      rw [eq_of_mem_support_pure _ hz]

theorem comparison :
  ∀ {F X : Type} [Field F] [Fintype F] [Fintype Fˣ]
    (full : Law F) (unit : Law Fˣ) (run : F × (Fin 6 → F) → Law X),
    uniform full → uniform unit →
    distance (PS.unrestricted full >>= run) (PS.key unit >>= run) ≤
      PS.keyFee (Fintype.card F) := by
  intro F X _ _ _ full unit run hu hv
  classical
  let p := PS.unrestricted full
  let cut := fun x : F × (Fin 6 → F) => if valid x then some x else none
  let test := fun (E : F × (Fin 6 → F) → Prop) x => ∃ a, cut x = some a ∧ E a
  have keep (E : F × (Fin 6 → F) → Prop) (x) : test E x ↔ valid x ∧ E x := by
    rcases x with ⟨x,y⟩
    by_cases ok : valid (x,y) <;> simp [test,cut,ok]
  have first : part cut p p :=
    fun E => prEvent_mono _ _ _ (fun x h => ((keep E x).mp h).2)
  have last : part cut p (PS.key unit) :=
    fun E => (prEvent_mono _ _ _ (fun x => (keep E x).mp)).trans (subset full unit hu hv E)
  refine (distance_bind_le_of_common_kernel _ _ run).trans ?_
  have miss : probability p (fun x => cut x = none) = PS.keyFee (Fintype.card F) := by
    simp only [cut,ite_eq_right_iff,reduceCtorEq,imp_false]
    unfold PS.keyFee
    rw [← eligible full hu]
    exact prEvent_not_eq_one_sub _ _
  simpa only [zero_add] using unmask cut p p p (PS.key unit) 0 (PS.keyFee (Fintype.card F))
    (distance_self p).le first last miss.le

end CredProofs.Security.Issuer.Change
