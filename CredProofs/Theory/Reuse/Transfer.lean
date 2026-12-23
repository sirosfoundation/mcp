import CredProofs.Theory.Reuse.Views
import CredProofs.Theory.Composition.Reconstruction

/-! §VI.B–C. Only one retained comparison is used, at a covered input with the same request. -/
namespace CredProofs.Theory.Reuse.Transfer
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance CredProofs.Theory.Composition

theorem projection_and_restoration : Paper.Lem.sandwich := by
  intro c I L N f a s k x w ok b
  refine ⟨distance_map s.retain _ _,?_⟩
  intro h δ localSim rebuild
  have exactSim : distance (s.simulated b x)
      ((s.retain <$> s.simulated b x) >>= s.restore h x) ≤ 0 := by
    rw [distance_congr rebuild EvalDistEq.rfl, distance_self]
  simpa only [add_zero] using Reconstruction.distance_le_retained_add_reconstruction_errors
    _ _ _ _ _ δ 0 (Views.restore_real s x w h k ok localSim) exactSim

theorem privacy_from_covered_projections : Paper.Transfer.privacy := by
  intro c L N f ms old new oldSim newSim head ε μ ν δ earlier cover hc rebuild
  rintro k ⟨i,q⟩ w ok
  let y : new.Input q := ⟨i,k,w⟩
  obtain ⟨x,yes,real,sim⟩ := cover q y ok
  have prior : distance (old.kept x) (old.keptSim oldSim x) ≤ ε :=
    (distance_map old.installation.retain _ _).trans (earlier _ _ _ yes)
  refine ((projection_and_restoration new.installation k (i,q) w ok newSim).2
    head δ hc (rebuild q y ok)).trans (add_le_add ?_ le_rfl)
  change distance (new.kept y) (new.keptSim newSim y) ≤ _
  refine (triangle _ (old.keptSim oldSim x) _).trans
    (add_le_add ?_ ((symmetry _ _).trans_le sim))
  rw [add_comm ε μ]
  exact (triangle _ (old.kept x) _).trans (add_le_add real prior)

theorem distance_with_public_input : Paper.Lem.simulatedCost := by
  intro U X p q k
  let augment : U → Law (U × X) := fun u => do return (u,← k u)
  have project (r : Law U) : (Prod.fst <$> (r >>= augment)) =ᵈ r := by
    simp only [augment,map_bind,map_pure]
    apply EvalDistEq.trans _ (show (r >>= pure) =ᵈ r by rw [bind_pure])
    exact EvalDistEq.bind_right r fun _ => EvalDistEq.bind_const _ _
  refine le_antisymm (distance_bind_le_of_common_kernel p q augment) ?_
  exact (distance_congr (project p) (project q)).symm.trans_le (distance_map Prod.fst _ _)

end CredProofs.Theory.Reuse.Transfer
