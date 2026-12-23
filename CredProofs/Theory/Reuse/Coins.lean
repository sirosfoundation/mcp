import CredProofs.Paper.Generic.Limits
import CredProofs.Lemmas.Probability.Separated

/-! §VI.D. Full experiments retain auxiliary setup and refused responses. -/
namespace CredProofs.Theory.Reuse.Coins
open OracleComp ENNReal Model Model.Installation Primitives

open Model.Examples Lemmas.Probability.Distance Lemmas.Probability.Separated

theorem average {T : Type} (k : Bool → Law T) (p : T → Prop) :
    probability (fair >>= k) p = (probability (k false) p + probability (k true) p)/2 := by
  unfold probability fair
  rw [bind_map_left, map_bind, prEvent_bind _ _ (measurable_of_finite _),
    ProbComp.lintegral_evalDist_uniformFin, Fin.sum_univ_two]
  norm_num

theorem fair_at (b : Bool) : probability fair (· = b) = (2 : Cost)⁻¹ := by
  change probability (fair >>= pure) (· = b) = _
  rw [average]
  cases b <;> simp [probability]

theorem answer (b : Bool) :
    Fin.cases (motive := fun _ : Fin 1 => Option Bool) (some b) (fun i => Fin.elim0 i) =
      fun _ => some b := by
  funext i
  fin_cases i
  rfl

theorem wellformed (c : Commitment) :
    (singleton c (fun _ => True)).WellFormed (question c (fun _ => True)) :=
  ⟨List.nodup_nil,Function.injective_id,by simp [question],
    fun _ => ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j,trivial⟩⟩

end CredProofs.Theory.Reuse.Coins
