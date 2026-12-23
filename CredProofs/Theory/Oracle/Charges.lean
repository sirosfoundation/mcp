import CredProofs.Theory.Oracle.Compatible
import CredProofs.Lemmas.Probability.Independent

/-! §V.B. Sum over the actual first positions. Failure and effort use the same local accepting sets with different numerators. -/
namespace CredProofs.Theory.Oracle.Charges
open OracleComp ENNReal Model Primitives

open Model.Replay
noncomputable section
variable {A W : Type} {o : Primitives.Oracle A W} (r : Replay A W o)
open scoped Classical
variable (x : r.Context) (w : r.Words) (i : Fin r.M) (j : Fin (r.q+r.M))
open Model.Trees.Star Position Lemmas.Probability.Expectation Lemmas.Probability.Shuffled
variable [Fintype W] (shuffle : W → Law (List W))
open Lemmas.Probability.Independent First
variable [Fintype r.Nonce] (b : Budget)

def item (k : Nat) : Cost :=
  if eligible r x w i j then (k : Cost) / (localSet r x w i j).card else 0

def ledger (k : Nat) : Cost := ∑ i, ∑ j, item r x w i j k

def lost (a : r.Attempt) : Prop :=
  r.accepts x (r.run x w) ∧ x.1.table (r.address (r.run x w).1 i) = none ∧
    ¬ succeeds (r.partner x (r.run x w) i) a.1

theorem one (law : Replay.randomOrder shuffle) (layout : r.layout b)
    (faith : r.faithful) (hx : possible r.contexts x) :
    probability (r.find shuffle x w i) (lost r x w i) ≤ ∑ j, item r x w i j b.width ∧
    mean (r.find shuffle x w i) (fun z => z.2) ≤ ∑ j, item r x w i j (Fintype.card W) := by
  by_cases live : r.accepts x (r.run x w) ∧ x.1.table (r.address (r.run x w).1 i) = none
  · obtain ⟨j,hj⟩ := has_position r x w i faith hx
    have ready : eligible r x w i j := ⟨live.1,live.2,hj⟩
    have entry (k : Nat) : (k : Cost) / (localSet r x w i j).card ≤
        ∑ t, item r x w i t k := by
      have e : item r x w i j k = _ := ite_eq_left ready
      exact e.ge.trans (Finset.single_le_sum (f := fun t => item r x w i t k)
        (fun _ _ => zero_le) (Finset.mem_univ _))
    exact ⟨(prEvent_mono _ _ _ (fun z h => h.2.2)).trans
      ((Compatible.failure r x w i j shuffle b law layout faith hx ready).trans (entry _)),
      (expected r x w i j shuffle law ready).trans (entry _)⟩
  have off : r.find shuffle x w i = pure (none,0) := by
    by_cases acc : r.accepts x (r.run x w)
    · have h : x.1.table (r.address (r.run x w).1 i) ≠ none := fun h => live ⟨acc,h⟩
      simp [find,acc,h]
    · simp [find,acc]
  rw [off,probability,on_pure]
  have no : ¬lost r x w i (none,0) := fun h => live ⟨h.1,h.2.1⟩
  simp [no,prEvent_pure_prop]

theorem total (law : Replay.randomOrder shuffle) (layout : r.layout b)
    (faith : r.faithful) (hx : possible r.contexts x) :
    let rs := independent r.M (r.find shuffle x w)
    probability rs (fun a => ∃ i, lost r x w i (a i)) ≤ ledger r x w b.width ∧
    mean rs (fun a => r.executions ((x,r.run x w),a)) ≤ 1 + ledger r x w (Fintype.card W) := by
  dsimp only
  constructor
  · exact prob_exists_bad_le_sum (r.find shuffle x w) (lost r x w) _
      (fun i => (one r x w i shuffle b law layout faith hx).1)
  · let rs := independent r.M (r.find shuffle x w)
    let wgt := fun (i : Fin r.M) (z : Fin r.M → r.Attempt) => ((z i).2 : Cost)
    have cost (z : Fin r.M → r.Attempt) :
        r.executions ((x,r.run x w),z) = 1 + ∑ i, wgt i z := by
      simp [executions,List.sum_ofFn,wgt]
    simp only [cost,plus]
    gcongr
    have move : mean rs (fun z => ∑ i, wgt i z) = ∑ i, mean rs (wgt i) := by
      generalize (Finset.univ : Finset (Fin r.M)) = s
      induction s using Finset.induction_on with
      | empty => simp [constant]
      | @insert i t hi ih =>
        simp only [Finset.sum_insert hi,Lemmas.Probability.Expectation.add,ih]
    rw [move]
    refine Finset.sum_le_sum fun i _ => ?_
    have h := (one r x w i shuffle b law layout faith hx).2
    rw [← same_mean (coordinate_law (r.find shuffle x w) i),under_map] at h
    exact h

theorem average (layout : r.layout b) (faith : r.faithful)
    (hx : possible r.contexts x) (k : Nat) :
    mean (ProbComp.sampleIID (r.q+r.M) o.fresh) (fun w => ledger r x w k) ≤
      ((b.multiplicity * (r.q+r.M) : Nat) : Cost) * ((k : Cost) / Fintype.card W) := by
  let : Nonempty W := Fintype.card_pos_iff.mp layout.1.1
  unfold mean ledger
  rw [tsum_fintype]
  simp only [Lines.words o.fresh layout.1.2]
  have each (j : Fin (r.q+r.M)) :
      ∑ w : r.Words, (Fintype.card r.Words : Cost)⁻¹ * ∑ i, item r x w i j k ≤
        b.multiplicity * ((k : Cost) / Fintype.card W) :=
    Lines.scaled (fun i w => localSet r x w i j) j (fun i w => same r x w i j) _ k
      (fun i w => eligible r x w i j) (fun i w => centre r x w i j)
      (fun w => multiplicity r x w j b layout faith hx)
  calc
    _ = ∑ j, ∑ w : r.Words, (Fintype.card r.Words : Cost)⁻¹ * ∑ i, item r x w i j k := by
      rw [Finset.sum_comm (s := Finset.univ) (t := (Finset.univ : Finset r.Words))]
      exact Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ _ := by
      refine (Finset.sum_le_sum (fun j _ => each j)).trans_eq ?_
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
      ac_rfl

end

end CredProofs.Theory.Oracle.Charges
