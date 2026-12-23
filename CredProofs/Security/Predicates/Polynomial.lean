import CredProofs.Lemmas.Algebra
import CredProofs.Schemes.Pseudonym

/-! §VII.A and App. C. Keep the signed coefficient order and the actual scope point. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Predicates.Polynomial
open OracleComp ENNReal Schemes Primitives

open Schemes.Pseudonym
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

noncomputable def representation (g h scope : G) (z : F) :
    Pseudonym.Open F →ₗ[F] (Fin 2 → G) × G where
  toFun := image g h scope z
  map_add' u v := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [image,add_smul,add_add_add_comm]
    · simp [image,mul_add,add_smul,add_add_add_comm]
  map_smul' c u := by
    refine Prod.ext (funext fun i => ?_) ?_
    · simp [image,smul_add,mul_smul]
    · simp [image,← mul_smul,mul_add,mul_left_comm z c]

theorem read (g h scope : G) (z : F) (C : Fin 2 → G) (nym : G) (a b : F × Pseudonym.Open F)
    (same : first g h scope z C nym a = first g h scope z C nym b) (diff : a.1 ≠ b.1) :
    image g h scope z (recover a b) = (C,nym) := by
  let L := representation g h scope z
  change L a.2 - a.1 • (C,nym) = L b.2 - b.1 • (C,nym) at same
  have hd : L a.2 - L b.2 = (a.1 - b.1) • (C,nym) := by
    rw [sub_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      have hh := sub_eq_sub_iff_add_eq_add.mp same
      simpa only [add_comm, add_left_comm, add_assoc] using hh)
  change L (recover a b) = _
  rw [recover, map_smul, map_sub, hd, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr diff), one_smul]

theorem matched (ok : (Fin 6 → F) → Prop) (z date : F) (scope : G) (m : Fin 6 → F)
    (hm : ok m) (hu : ok (change z date m)) (hne : date ≠ m 1) :
    let u := change z date m
    u 1 = date ∧ m ≠ u ∧ Pseudonym.matched ok z scope m u := by
  have e : change z date m 1 = date := by simp [change]
  refine ⟨e,fun eq => hne (e.symm.trans (congrFun eq.symm 1)),hm,hu,?_,?_⟩
  · simp [change]
  · unfold Pseudonym.nym
    rw [e]
    simp [change,mul_sub,add_assoc]

end CredProofs.Security.Predicates.Polynomial
