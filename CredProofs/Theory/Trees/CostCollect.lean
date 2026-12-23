import CredProofs.Theory.Trees.CostBind
import CredProofs.Theory.Trees.CollectCostWeights

/-! App. D.C. The expected lookup count of the actual collector. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding MeasureTheory ProbabilityTheory ENNReal

namespace Socket

open CredProofs.Model.Trees.Star

variable {Chal : Type} [DecidableEq Chal] {P : ℕ} {α W : Type}

private theorem toFinset_erase_get (l : List Chal) (hn : l.Nodup) (i : Fin l.length) :
    (l.eraseIdx i).toFinset = l.toFinset.erase (l.get i) := by
  have hp := perm_getElem_eraseIdx l i i.isLt
  have hnot := (List.nodup_cons.mp (hp.nodup_iff.mp hn)).1
  ext x
  have he := hp.mem_iff (a := x)
  simp only [List.mem_cons] at he
  simp only [List.mem_toFinset, Finset.mem_erase]
  rw [he]
  refine ⟨fun h => ⟨?_, Or.inr h⟩, fun h => h.2.resolve_left h.1⟩
  rintro rfl
  exact hnot h

private theorem sum_getElem (l : List Chal) (hn : l.Nodup) (F : Chal → ℝ≥0∞) :
    ∑ i : Fin l.length, F (l.get i) = ∑ x ∈ l.toFinset, F x := by
  refine Finset.sum_bij (fun i _ => l.get i) (fun i _ => by simp) ?_ ?_ ?_
  · exact fun a _ b _ h => hn.injective_get h
  · intro x hx
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp hx)
    exact ⟨i, Finset.mem_univ _, rfl⟩
  · intros; rfl

private theorem expectedCalls_uniform_draw {Y : Type} (n : ℕ)
    (k : Fin (n + 1) → ProbComp (Y × ℕ)) :
    expectedCalls ((liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= k) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ i, expectedCalls (k i) := by
  classical
  let : MeasurableSpace (Fin (n + 1)) := ⊤
  rw [expectedCalls_bind, lintegral_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalDist_liftM_unifSpec_query, uniformOn_univ]
  simp [mul_comm]

/-- The expected cost of the collector equals the finite-set recurrence with the child's
unconditional expected cost and its two branch probabilities. -/
theorem expectedCalls_collectChildren (T : (Fin P → Chal) → α)
    (child : Chal → OracleComp (LookupSpec P Chal α) (Option W))
    (r : ℕ) (l : List Chal) (hn : l.Nodup) :
    expectedCalls ((simulateQ (coins (S := ℕ) + counted T)
      (collectChildren (lsample P Chal α) child r l)).run 0) =
      collectCost
        (fun x => Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (child x)).run 0}[z.1.isSome])
        (fun x => Pr{let z ← (simulateQ (coins (S := ℕ) + counted T) (child x)).run 0}[¬ z.1.isSome])
        (fun x => expectedCalls ((simulateQ (coins (S := ℕ) + counted T) (child x)).run 0))
        r l.toFinset := by
  classical
  let go := fun r l s => (simulateQ (coins (S := ℕ) + counted T)
    (collectChildren (lsample P Chal α) child r l)).run s
  let run := fun x => (simulateQ (coins (S := ℕ) + counted T) (child x)).run 0
  let h := fun x => Pr{let z ← run x}[z.1.isSome]
  let fail := fun x => Pr{let z ← run x}[¬ z.1.isSome]
  let cost := fun x => expectedCalls (run x)
  change expectedCalls (go r l 0) = collectCost h fail cost r l.toFinset
  induction hl : l.length using Nat.strong_induction_on generalizing l r with
  | ind len ih =>
    cases l with
    | nil => simp [go]
    | cons a tail =>
      cases r with
      | zero => simp [go]
      | succ r =>
        rw [collectCost_succ, List.toFinset_card_of_nodup hn, ← sum_getElem _ hn]
        simp only [go, collectChildren_cons, simulateQ_bind, StateT.run_bind,
          lsample, QueryImpl.simulateQ_add_liftM_query_left, coins,
          QueryImpl.liftTarget_apply_run, QueryImpl.ofLift_apply, bind_map_left]
        rw [expectedCalls_uniform_draw]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        let rest := (a :: tail).eraseIdx (i : ℕ)
        let x := (a :: tail).get i
        have hrest : rest.Nodup := hn.sublist (List.eraseIdx_sublist _ _)
        have hlen : rest.length < len := by
          rw [← hl, List.length_eraseIdx_of_lt i.isLt]
          simp
        have htail (k : ℕ) :
            expectedCalls (go k rest 0) = collectCost h fail cost k ((a :: tail).toFinset.erase x) := by
          rw [← toFinset_erase_get (a :: tail) hn i]
          exact ih rest.length hlen k rest hrest rfl
        have hfinish (k s : ℕ) :
            expectedCalls (go k rest s) =
              (s : ℝ≥0∞) + collectCost h fail cost k ((a :: tail).toFinset.erase x) := by
          calc
            _ = (s : ℝ≥0∞) + expectedCalls (go k rest 0) := expectedCalls_counted_start T _ s
            _ = _ := by rw [htail]
        apply expectedCalls_bind_option
        rintro ⟨_ | w, s⟩
        · exact hfinish (r + 1) s
        · simp only [simulateQ_map, StateT.run_map]
          change expectedCalls ((fun z => (w :: z.1, z.2)) <$> go r rest s) =
            (s : ℝ≥0∞) + collectCost h fail cost r ((a :: tail).toFinset.erase x)
          rw [expectedCalls_map_output (w :: ·)]
          exact hfinish r s

end Socket

end CredProofs.Model.Trees
