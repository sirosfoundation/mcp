import CredProofs.Schemes.Supply
import CredProofs.Lemmas.Probability.Rate
import CredProofs.Lemmas.Probability.OptionalProjection

/-! §VII.C. Restrict each independent coordinate before changing to the nonzero issuer law. -/
namespace CredProofs.Security.Issuer.Units
open OracleComp ENNReal Schemes

open Lemmas.Probability.Expectation Lemmas.Probability.Independent Lemmas.Probability.Rate
open Lemmas.Probability.OptionalProjection Lemmas.Probability.Distance
variable {F : Type} [Field F] [Fintype F] [Fintype Fˣ]
variable (full : Law F) (unit : Law Fˣ) (hu : uniform full) (hv : uniform unit)

include hu hv in
theorem restrict (f : F → Cost) (g : Fˣ → Cost) (zero : f 0 = 0)
    (bound : ∀ a : Fˣ, f a ≤ g a) : mean full f ≤ mean unit g := by
  classical
  have inj : Function.Injective (fun a : Fˣ => (a : F)) := Units.val_injective
  let s := Finset.univ.image (fun a : Fˣ => (a : F))
  have small : (Fintype.card F : Cost)⁻¹ ≤ (Fintype.card Fˣ : Cost)⁻¹ := by
    exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Fintype.card_le_of_injective _ inj)
  unfold uniform at hu hv
  simp only [mean,hu,hv,tsum_fintype]
  have sub : ∑ x ∈ s, (Fintype.card F : Cost)⁻¹ * f x =
      ∑ x : F, (Fintype.card F : Cost)⁻¹ * f x := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro a _ ha
    by_cases h : a = 0
    · simp [h,zero]
    exact (ha (Finset.mem_image.mpr ⟨Units.mk0 a h,Finset.mem_univ _,rfl⟩)).elim
  rw [← sub]
  unfold s
  rw [Finset.sum_image inj.injOn]
  exact Finset.sum_le_sum fun a _ => mul_le_mul' small (bound a)

include hu hv in
theorem vector (n : Nat) (E : (Fin n → F) → Prop) :
    probability (independent n (X:=fun _ => F) (fun _ => full)) (fun v => (∀ i, v i ≠ 0) ∧ E v) ≤
    probability (independent n (X:=fun _ => Fˣ) (fun _ => unit)) (fun v => E (fun i => (v i : F))) := by
  induction n with
  | zero =>
    have eq : (fun i : Fin 0 => (i.elim0 : F)) = (fun i : Fin 0 => ((i.elim0 : Fˣ) : F)) :=
      funext fun i => i.elim0
    simp [probability,independent,eq]
  | succ n ih =>
    rw [draw_succ,draw_succ,bind_probability,bind_probability]
    apply restrict full unit hu hv
    · simp [probability,Fin.forall_fin_succ]
    · intro a
      simp only [probability,prEvent_map,Fin.forall_fin_succ,Fin.cases_zero,
        Fin.cases_succ]
      have h := ih (fun v => E (Fin.cases (motive:= fun _ => F) a.val v))
      have eq (v : Fin n → Fˣ) :
          (fun i => (Fin.cases (motive:= fun _ => Fˣ) a v i : F)) =
            Fin.cases (motive:= fun _ => F) a.val (fun i => (v i : F)) := by
        funext i
        cases i using Fin.cases <;> simp
      simp_rw [eq]
      refine le_trans ?_ h
      exact prEvent_mono _ _ _ (fun v hv => ⟨hv.1.2,hv.2⟩)

end CredProofs.Security.Issuer.Units
