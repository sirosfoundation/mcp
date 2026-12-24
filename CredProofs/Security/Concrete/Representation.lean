import CredProofs.Schemes.Readers
import CredProofs.Security.Concrete.Scalars

/-! App. D. Distinct challenges identify a linear target. A nonzero
    group element has a nonzero coordinate in a cyclic group. -/
namespace CredProofs.Security.Concrete.Representation
open Schemes Concrete.Scalars

theorem linear {F V T : Type} [Field F] [AddCommGroup V] [Module F V] [AddCommGroup T]
    [Module F T] (L : V →ₗ[F] T) (target : T) (p q : F × V)
    (first : L p.2 - p.1 • target = L q.2 - q.1 • target) (ne : p.1 ≠ q.1) :
    L (Readers.diff p q) = target := by
  have eq : L p.2 - L q.2 = (p.1-q.1) • target := by
    rw [sub_smul,sub_eq_sub_iff_add_eq_add]
    simpa only [add_comm] using sub_eq_sub_iff_add_eq_add.mp first
  rw [Readers.diff,map_smul,map_sub,eq,inv_smul_smul₀ (sub_ne_zero.mpr ne)]

variable {G : Type} [AddCommGroup G] [Module Fr G]

theorem coordinate (base x : G) (cyclic : ∀ y : G, ∃ d : Fr, d • base = y)
    (nz : x ≠ 0) : ∃ t : Frˣ, t.val • base = x := by
  obtain ⟨d,rfl⟩ := cyclic x
  have ne : d ≠ 0 := by rintro rfl; exact nz (zero_smul _ _)
  exact ⟨Units.mk0 d ne,rfl⟩

end CredProofs.Security.Concrete.Representation
