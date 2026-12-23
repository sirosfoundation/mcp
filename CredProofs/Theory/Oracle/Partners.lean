import CredProofs.Theory.Oracle.Original

/-! §V.B. Replays use the same context and retain the original result. Success, residual and cost claims are unconditional. -/
namespace CredProofs.Theory.Oracle.Partners
open OracleComp ENNReal Model Primitives

open Model.Replay
noncomputable section
variable {A W : Type} {o : Primitives.Oracle A W} (r : Replay A W o)
open Lemmas.Probability.Expectation Original
variable [Fintype W] [Fintype r.Nonce] (b : Budget) (shuffle : W → Law (List W))

theorem partners (layout : r.layout b) (faith : r.faithful) (law : Replay.randomOrder shuffle) :
    probability (r.trials shuffle) (absent r) ≤
      ((b.multiplicity * (r.q+r.M) : Nat) : Cost) * ((b.width : Cost) / Fintype.card W) := by
  unfold trials
  rw [bind_probability]
  refine bound _ _ _ fun x hx => ?_
  rw [bind_probability]
  refine (monotone _ _ _ ?_).trans (Charges.average r x b layout faith hx b.width)
  intro w _
  simp only [probability,bind_pure_comp,prEvent_map]
  exact (Charges.total r x w shuffle b law layout faith hx).1

theorem effort (layout : r.layout b) (faith : r.faithful) (law : Replay.randomOrder shuffle) :
    mean (r.trials shuffle) r.executions ≤ 1 + ((b.multiplicity * (r.q+r.M) : Nat) : Cost) := by
  unfold trials
  rw [under_bind]
  refine bound _ _ _ fun x hx => ?_
  rw [under_bind]
  refine (monotone _ _ (fun w => 1 + Charges.ledger r x w (Fintype.card W)) ?_).trans ?_
  · intro w _
    simp only [bind_pure_comp,under_map]
    exact (Charges.total r x w shuffle b law layout faith hx).2
  · rw [plus]
    have h := Charges.average r x b layout faith hx (Fintype.card W)
    let : Nonempty W := Fintype.card_pos_iff.mp layout.1.1
    rw [ENNReal.div_self (by simp) (by simp),mul_one] at h
    exact add_le_add le_rfl h

theorem replay : Paper.Th.replay := by
  intro A W o r _ _ b shuffle e layout faith law resolves
  refine ⟨marginal r shuffle, Original.unsupported r shuffle e,?_,
    effort r b shuffle layout faith law⟩
  exact (separate r shuffle e resolves).trans
    (add_le_add (add_le_add (add_le_add (nonce r shuffle b layout)
      (partners r b shuffle layout faith law)) le_rfl) le_rfl)

end

end CredProofs.Theory.Oracle.Partners
