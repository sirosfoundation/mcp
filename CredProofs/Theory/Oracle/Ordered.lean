import CredProofs.Paper.Generic.SharedOracle
import CredProofs.Paper.Generic.AppendixC
import CredProofs.Lemmas.Probability.Bind
import CredProofs.Lemmas.Probability.Distance

/-! §V.A. The complete verifier report is a common randomized continuation. The two inductions use separate premises. -/
namespace CredProofs.Theory.Oracle.Ordered
open OracleComp ENNReal Model Model.Installation Primitives

open Lemmas.Probability.Distance Lemmas.Probability.Bind

theorem suffix : Paper.Lem.suffix := by
  intro X H Y first sim last k good passes
  constructor
  · intro α β prior ok
    exact (prob_bind_le_bad_add first last (fun x => ¬ good x) _ β
      (fun x hx h => ok x hx (not_not.mp h))).trans (add_le_add prior le_rfl)
  · intro α β prior ok
    rw [add_comm]
    refine (triangle _ ((Prod.fst <$> first) >>= k) _).trans
      (add_le_add ?_ ((distance_bind_le_of_common_kernel _ _ _).trans prior))
    rw [bind_map_left]
    exact distance_bind_le_on_support first last (fun x => k x.1) ok

variable {A W : Type} {o : Primitives.Oracle A W} (d : Model.Ordered o)
  (start : Cost) (loss : Nat → Cost)

theorem process_failure (rule : d.reliable start loss) (n : Nat) (hn : n ≤ d.rounds) :
    probability (d.path n) (fun x => ¬ d.intact n x) ≤ start + ∑ j ∈ Finset.range n, loss j := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty,add_zero] using rule.1
  | succ n ih =>
    rw [Finset.sum_range_succ,← add_assoc]
    exact (prob_bind_le_bad_add (d.path n) (d.transition n) (fun x => ¬ d.intact n x)
      (fun y => ¬ d.intact (n+1) y) (loss n) (fun x hx good =>
        rule.2.1 n hn x hx (not_not.mp good))).trans
      (add_le_add (ih (Nat.le_of_succ_le hn)) le_rfl)

theorem process_private (b : d.Simulator) (rule : d.localPrivacy b start loss)
    (n : Nat) (hn : n ≤ d.rounds) :
    distance (d.view <$> d.path n)
      (evolve (b.prepare d.initial) (d.publicStep b) n) ≤ start + ∑ j ∈ Finset.range n, loss j := by
  induction n with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty,add_zero] using! rule.1
  | succ n ih =>
    let q := evolve (b.prepare d.initial) (d.publicStep b) n
    change distance (d.view <$> (d.path n >>= d.transition n)) (q >>= d.publicStep b n) ≤ _
    rw [map_bind,Finset.sum_range_succ,← add_assoc,add_comm _ (loss n)]
    refine (triangle _ ((d.view <$> d.path n) >>= d.publicStep b n) _).trans
      (add_le_add ?_ ((distance_bind_le_of_common_kernel _ _ _).trans (ih (Nat.le_of_succ_le hn))))
    rw [bind_map_left]
    exact distance_bind_le_on_support _ _ _ (rule.2 n hn)

theorem ordered : Paper.Th.ordered := by
  intro A W o d
  constructor
  · intro α ε rule
    have H := process_failure d α ε rule d.rounds le_rfl
    refine le_trans (b := probability (d.path d.rounds) (fun x => ¬ d.intact d.rounds x) + 0)
      (prob_bind_le_bad_add (d.path d.rounds) (fun x => d.finish (d.view x)) _
        (fun r => r.verdict ≠ some true) 0 ?_) (by simpa using H)
    intro x hx valid
    exact le_of_eq ((prEvent_eq_zero_iff _ _).mpr fun r hr no =>
      no (rule.2.2 x hx (not_not.mp valid) r hr))
  · intro b α ε _ rule
    have H := process_private d α ε b rule d.rounds le_rfl
    have finish := (distance_bind_le_of_common_kernel _ _ d.finish).trans H
    rw [bind_map_left] at finish
    exact finish

end CredProofs.Theory.Oracle.Ordered
