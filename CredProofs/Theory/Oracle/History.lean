import CredProofs.Paper.Generic.SharedOracle
import CredProofs.Lemmas.Probability.Expectation

/-! §V.C. Retain the report, verifier state and all observer choices. Charge only actual requests under the held credential. -/
namespace CredProofs.Theory.Oracle.History
open OracleComp ENNReal Model Primitives

open Lemmas.Probability.Expectation Lemmas.Probability.Distance
noncomputable section
variable {A W : Type} {o : Primitives.Oracle A W} (h : Model.History o)
    (b : h.Simulator) (loss : h.Public → h.Request → Table A W → Cost)
    (g : h.Public) (w : h.Credential)

def ledger (t : h.Trace) : Cost :=
  (t.2.map fun r => loss g r.chosen.1 r.prior).sum

def next (j : Nat) (t : h.Trace) : Cost :=
  mean (h.ask g j t) fun z => loss g z.1.1 z.2

theorem ledger_mean (s : h.Simulator) (j : Nat) (t : h.Trace) :
    mean (h.round s g j t) (ledger h loss g) = ledger h loss g t + next h loss g j t := by
  simp only [Model.History.round,under_bind,on_pure,ledger,List.map_append,List.map_singleton,
    List.sum_append,List.sum_singleton,constant,plus,next]

theorem ledger_step (s : h.Simulator) (j : Nat) :
    mean (h.prefixLaw s g (j+1)) (ledger h loss g) =
      mean (h.prefixLaw s g j) (ledger h loss g) +
        mean (h.prefixLaw s g j) (next h loss g j) := by
  change mean (h.prefixLaw s g j >>= h.round s g j) _ = _
  rw [under_bind]
  simp only [ledger_mean,Lemmas.Probability.Expectation.add]

theorem one_round (localBound : ∀ q t, h.reachable g w q t →
    distance (h.showReal g w q t) (b g q t) ≤ loss g q t)
    (j : Nat) (hj : j < h.rounds g) (t : h.Trace)
    (ht : possible (h.prefixLaw (fun x => h.showReal x w) g j) t) :
    distance (h.round (fun x => h.showReal x w) g j t) (h.round b g j t) ≤
      next h loss g j t := by
  refine integrate (h.ask g j t) _ _ _ ?_
  rintro ⟨⟨q,a⟩,u⟩ hq
  have reached : h.reachable g w q u := ⟨j,hj,t,ht,a,hq⟩
  exact (distance_bind_le_of_common_kernel (h.showReal g w q u) (b g q u) _).trans
    (localBound q u reached)

theorem fixed_history (ok : ∀ q t, h.reachable g w q t →
    distance (h.showReal g w q t) (b g q t) ≤ loss g q t)
    (j : Nat) (hj : j ≤ h.rounds g) :
    distance (h.prefixLaw (fun x => h.showReal x w) g j) (h.prefixLaw b g j) ≤
      mean (h.prefixLaw (fun x => h.showReal x w) g j) (ledger h loss g) := by
  induction j with
  | zero =>
    simp only [Model.History.prefixLaw,evolve,distance_self,zero_le]
  | succ j ih =>
    rw [ledger_step]
    exact (weighted _ _ _ _ _ (one_round h b loss g w ok j hj)).trans
      (add_le_add (ih (Nat.le_of_succ_le hj)) le_rfl)

theorem fixed : Paper.Lem.historyAt := by
  intro A W o h b loss g w ok
  exact fixed_history h b loss g w ok _ le_rfl

theorem history : Paper.Th.history := by
  refine ⟨fixed,?_⟩
  intro A W o h pub b loss law marginal localBound
  let k := fun g => do return (g, ← h.prefixLaw b g (h.rounds g))
  have project := (show _ =ᵈ _ from marginal).bind_left k
  rw [bind_map_left] at project
  unfold Model.History.charge
  refine (distance_congr (p := h.real law) EvalDistEq.rfl project.symm).trans_le ?_
  unfold Model.History.real
  rw [under_bind]
  apply integrate
  rintro ⟨g,w⟩ hw
  have localH := fixed h b loss g w (localBound g w hw)
  have proj := (distance_map (Prod.mk g) _ _).trans localH
  simp only [map_eq_bind_pure_comp,Function.comp_def] at proj
  simp only [under_bind,on_pure]
  exact proj
end

end CredProofs.Theory.Oracle.History
