import CredProofs.Theory.Reuse.Coins

/-! §VI.D. A public label selected after setup need not satisfy the bound for a fixed choice. -/
namespace CredProofs.Theory.Reuse.Label
open OracleComp ENNReal Model Model.Installation Primitives

open Model.Examples Lemmas.Probability.Separated

theorem single {n : Nat} (ctx : Fin n → Bool) :
    probability (ProbComp.sampleIID n fair) (· = ctx) = ((2 : Cost)^n)⁻¹ := by
  unfold probability ProbComp.sampleIID
  rw [prEvent_congr (Fin.mOfFn n (fun _ => fair)) (fun x => x = ctx) (fun x => ∀ i, x i = ctx i) (fun _ => funext_iff)]
  induction n with
  | zero => simp [Fin.mOfFn]
  | succ n ih =>
    have together := prEvent_bind_bind_and fair (Fin.mOfFn n (fun _ => fair))
      (fun a => a = ctx 0) (fun tail => ∀ i, tail i = ctx i.succ)
    have h := ih (fun i => ctx i.succ)
    rw [show Pr{let x ← fair}[x = ctx 0] = (2 : Cost)⁻¹ from Coins.fair_at _,h] at together
    simp only [ENNReal.inv_pow] at together ⊢
    simpa only [Fin.mOfFn_succ, map_bind, bind_pure_comp, Functor.map_map, Function.comp_def,
      Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ, pow_succ'] using together

theorem fixed {n : Nat} (ctx : Fin n → Bool) (b : Bool) :
    distance (labelled n b (fun _ => ctx)) (labelled n false (fun _ => ctx)) ≤
      ((2 : Cost)^n)⁻¹ := by
  let : MeasurableSpace (Fin n → Bool) := ⊤
  let : MeasurableSpace ((Fin n → Bool) × Bool) := ⊤
  let draw := ProbComp.sampleIID n fair
  let expose := fun (secret : Bool) (j : Fin n → Bool) =>
    (pure (j, if ctx = j then secret else false) : Law ((Fin n → Bool) × Bool))
  have step := measureETVDist_bind_bind_le_of_bad draw (expose b) (expose false)
    Measurable.of_discrete Measurable.of_discrete (bad := {j | j = ctx})
    MeasurableSet.of_discrete 0 (by
      refine ae_evalDist_of_forall_mem_support draw (fun j _ hj => ?_)
      have ne : ctx ≠ j := Ne.symm (show j ≠ ctx from hj)
      simp only [expose, ne, ite_false,measureETVDist_self,le_refl])
  rw [zero_mul,add_zero,← prEvent_eq_evalDist_of_discrete draw (fun j => j = ctx)] at step
  exact step.trans_eq (single ctx)

theorem read_current (n : Nat) :
    distance (labelled n false id) (labelled n true id) = 1 := by
  apply extreme _ _ (fun z => z.2 = false)
  · apply (prEvent_eq_one_iff _ _).mpr
    intro x h
    simp only [labelled,mem_support_bind_iff,mem_support_pure_iff] at h
    obtain ⟨j,_,rfl⟩ := h
    simp
  · apply (prEvent_eq_zero_iff _ _).mpr
    intro x h
    simp only [labelled,mem_support_bind_iff,mem_support_pure_iff] at h
    obtain ⟨j,_,rfl⟩ := h
    simp

theorem label_choice : Paper.Ex.labelChoice := fun n => ⟨fixed,read_current n⟩

end CredProofs.Theory.Reuse.Label
