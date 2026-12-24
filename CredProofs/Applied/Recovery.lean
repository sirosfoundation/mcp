import CredProofs.Theory.Oracle.Partners
import CredProofs.Paper.Concrete.Attribution

/-! Appendices B and C. Specialize the partner experiment, retaining the original at a cutoff. -/
namespace CredProofs.Applied.Recovery
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Theory.Oracle Theory.Oracle.Original
open Lemmas.Probability.Expectation Lemmas.Probability.Bind Lemmas.Probability.Events

theorem entries : Paper.Recovery.entries := by
  intro A W o game _ _ keyed pm u q width sh e _ slots layout faith order join
  obtain ⟨eq,no,bound,price⟩ := Partners.replay game _ sh e layout faith order join
  have count : 1*(game.q+game.M) = q+(1+keyed.toNat)*game.M := by rw [slots]; ring
  dsimp only at bound price ⊢
  rw [count] at bound price
  refine ⟨eq,?_,?_,no,bound,price⟩
  · simp only [Readers.experiment,Functor.map_map]
    exact marginal game sh
  · unfold Readers.experiment probability
    rw [prEvent_map]
    rfl

variable {A W : Type} {o : Oracle A W} (r : Replay A W o) (t : Nat)
  (sh : W → Law (List W)) (e : r.Reader)

theorem tail (P : r.Trial → Prop) (q : Nat)
    (hi : mean (r.trials sh) r.executions ≤ ((q+7 : Nat) : Cost))
    (stop : ∀ z, P z → t < (List.ofFn fun i => (z.2 i).2).sum) :
    probability (r.trials sh) P ≤ ((q+7 : Nat) : Cost) / ((t+1 : Nat) : Cost) := by
  rw [ENNReal.le_div_iff_mul_le (.inl (by positivity)) (.inl (ENNReal.natCast_ne_top _))]
  refine le_trans ?_ hi
  rw [← charge]
  simp only [mean,← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun z => ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  by_cases event : P z
  · rw [fee_true event,one_mul]
    exact (Nat.cast_le.mpr (stop z event)).trans le_add_self
  · rw [fee_false event,zero_mul]
    exact bot_le

theorem cut (keep : r.Trial → Prop) (join : r.resolves e sh) :
    probability (r.trials sh) (fun z => r.accepts z.1.1 z.1.2 ∧ ¬(keep z ∧ r.recovered e z)) ≤
      probability (r.trials sh) (contact r) + probability (r.trials sh) (absent r) +
      probability (r.trials sh) (fun z => keep z ∧ e.issuerEvent z) +
      probability (r.trials sh) (fun z => keep z ∧ e.localEvent z) +
      probability (r.trials sh) (fun z => ¬keep z) := by
  let fail := fun z : r.Trial =>
    (((contact r z ∨ absent r z) ∨ (keep z ∧ e.issuerEvent z)) ∨
      (keep z ∧ e.localEvent z)) ∨ ¬keep z
  refine le_trans (b := probability (r.trials sh) fail) (prob_mono _ ?_) ?_
  · rintro z hz ⟨pass,miss⟩
    by_cases run : keep z
    · left
      by_cases old : contact r z
      · exact .inl (.inl (.inl old))
      by_cases lost : absent r z
      · exact .inl (.inl (.inr lost))
      have pairs : ∀ i, succeeds (r.partner z.1.1 z.1.2 i) (z.2 i).1 := by
        intro i
        by_contra err
        apply lost
        refine ⟨i,pass,?_,err⟩
        by_contra h
        exact old ⟨_,Option.isSome_iff_ne_none.mpr h,_,i,rfl,(pass.2 i).1⟩
      rcases join z hz pass pairs with h|h|h
      · exact False.elim (miss ⟨run,h⟩)
      · exact .inl (.inr ⟨run,h⟩)
      · exact .inr ⟨run,h⟩
    · exact .inr run
  · exact (prEvent_or_le _ _ _).trans (add_le_add
      ((prEvent_or_le _ _ _).trans (add_le_add
        ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl)) le_rfl)) le_rfl)


theorem capped : Paper.Recovery.capped := by
  intro A W o r _ _ u q width t sh e positions calls layout faith law resolves
  let ran := fun z : r.Trial => decide ((List.ofFn fun i => (z.2 i).2).sum ≤ t)
  let keep := fun z => ran z = true
  refine ⟨?_,?_,?_,?_⟩
  · simp only [Functor.map_map]
    exact marginal r sh
  · intro z hz
    rw [possible,support_map] at hz
    obtain ⟨s,_,rfl⟩ := hz
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_right (min_le_left _ _) 1)
  · refine (Original.unsupported r sh e).trans ?_
    exact prob_mono _ fun _ _ f => ⟨f.1,fun h => f.2 h.2⟩
  · have old := nonce r sh _ layout
    have bill := Partners.partners r _ sh layout faith law
    have work := Partners.effort r _ sh layout faith law
    simp only [Nat.mul_one,Nat.one_mul,calls,positions,Nat.add_assoc] at old bill work
    have price : mean (r.trials sh) r.executions ≤ ((q+7 : Nat) : Cost) :=
      work.trans (le_of_eq (by push_cast; ring))
    have timeout := tail r t sh (fun z => ¬keep z) q price fun z h =>
      lt_of_not_ge (fun ran' => h (decide_eq_true ran'))
    refine (cut r sh e keep resolves).trans ?_
    exact add_le_add (add_le_add (add_le_add (add_le_add old bill) le_rfl) le_rfl) timeout

end CredProofs.Applied.Recovery
