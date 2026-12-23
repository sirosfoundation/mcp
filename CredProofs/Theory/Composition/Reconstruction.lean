import CredProofs.Paper.Generic.Composition
import CredProofs.Lemmas.Probability.Distance

/-! §IV.E. The same randomized reconstruction is defined on both input laws. -/
namespace CredProofs.Theory.Composition.Reconstruction
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance

theorem distance_le_retained_add_reconstruction_errors : Paper.Lem.rebuild := by
  intro X Y x y x' y' k α β hx hy
  calc
    _ ≤ distance x' (x >>= k) + distance (x >>= k) y' := triangle _ _ _
    _ ≤ α + (distance x y + β) := add_le_add hx
      ((triangle _ (y >>= k) _).trans (add_le_add (distance_bind_le_of_common_kernel x y k)
        ((symmetry _ _).trans_le hy)))
    _ = _ := by rw [← add_assoc,add_comm α]

end CredProofs.Theory.Composition.Reconstruction
