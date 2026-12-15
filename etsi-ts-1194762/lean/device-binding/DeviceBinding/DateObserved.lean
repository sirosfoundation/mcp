-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateReplay
import DeviceBinding.BbsDrawVisible
import Socket.Credential.AdaptiveSession

/-! # Public observation of an issuance and a verifier replay

Use the same continuation on the real and simulated caches, even off
honest support. Keep the distinction between signing refusal and an
aborted presentation. The issuer exponent is only used in the proof
that the public refusal sampler has the correct distribution.
-/

namespace DeviceBinding.DateComparison
open AcceptedTranscript Star Socket Socket.Credential AnonymousEnrollment
open OracleComp OracleSpec ENNReal MeasureTheory
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2000000

variable {A B Z : Type}

theorem mix_cost (draw : ProbComp A) (f g : A → ProbComp B)
    (ε : ℝ≥0∞) (bound : ∀ a, Session.tv (f a) (g a) ≤ ε) :
    Session.tv (draw >>= f) (draw >>= g) ≤ ε := by
  refine (Session.weighted draw draw f g (fun _ => ε) (fun a _ => bound a)).trans ?_
  rw [Session.same, zero_add]
  exact Session.average_le _ _ (fun _ _ => le_rfl)

theorem keep_cost (real sim : ProbComp A) (f : A → B) :
    Session.tv (f <$> real) (f <$> sim) ≤ Session.tv real sim := by
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  exact Session.postprocess _ _ _

/-- The same random setup is retained on both sides. A label may be
non-injective, so it need only expose the actual public parameters. -/
theorem public_cost (draw : ProbComp Z) (label : Z → A) (real sim : Z → ProbComp B)
    (cost : Z → ℝ≥0∞) (ok : ∀ z ∈ support draw, Session.tv (real z) (sim z) ≤ cost z) :
    Session.tv (draw >>= fun z => Prod.mk (label z) <$> real z)
      (draw >>= fun z => Prod.mk (label z) <$> sim z) ≤ Session.average draw cost := by
  refine (Session.weighted _ _ _ _ cost (fun z hz =>
    (keep_cost _ _ _).trans (ok z hz))).trans ?_
  rw [Session.same,zero_add]

theorem replay_cost {S P F : Fin 2 → Type} {H Out : Type} [DecidableEq H]
    (V : StarSetting 2 S P F H FieldWord (BbsDate.Decorated Out))
    (real sim : ProbComp (Result H Out)) :
    Session.tv (recorded V real) (recorded V sim) ≤ Session.tv real sim :=
  Session.postprocess real sim (fun z => do
    let answer ← replay V z
    pure (z,answer))

theorem issue_cost {L : ℕ} {G : Type} [AddCommGroup G] [Module BLSScalar G]
    (g : SigGens G L) (dom x : BLSScalar) (M : Fin L → BLSScalar)
    (next : G → BLSScalar → ProbComp A) (key : x ≠ 0) (nz : Bm g dom M ≠ 0)
    (view : ProbComp A) (ε : ℝ≥0∞)
    (close : ∀ a e, e ≠ 0 → SigEq g dom x M a e → Session.tv (next a e) view ≤ ε) :
    Session.tv (BbsDraw.observe <$> BbsDraw.issue g dom x M next)
      (BbsDraw.model view) ≤ ε := by
  let : MeasurableSpace (Option A) := ⊤
  have law := (BbsDraw.publicFlag x key).bind_left
    (fun stop => if stop then pure none else some <$> view)
  rw [BbsDraw.model,Session.tv,measureETVDist_congr EvalDistEq.rfl law.symm]
  rw [BbsDraw.issue,map_bind,bind_map_left]
  refine mix_cost _ _ _ _ fun e => ?_
  by_cases bad : e = 0 ∨ x + e = 0
  · have refuse : checkedBbsSign g dom x e M = none := by
      classical
      rcases bad with rfl|z
      · simp [checkedBbsSign]
      · simp [checkedBbsSign,z]
    simp only [refuse,BbsDraw.flag,decide_eq_true_eq,ite_eq_left bad,map_pure]
    change Session.tv (pure (none : Option A)) (pure none) ≤ ε
    rw [Session.same]
    exact zero_le
  · obtain ⟨ne,den⟩ := not_or.mp bad
    obtain ⟨ok,sig⟩ := checkedBbsSign_success g dom x e M key ne den nz
    simp only [ok,BbsDraw.flag,decide_eq_true_eq,ite_eq_right bad,map_bind,map_pure]
    change Session.tv (next ((x + e)⁻¹ • Bm g dom M) e >>= pure ∘ some) (some <$> view) ≤ ε
    rw [← map_eq_bind_pure_comp]
    exact (keep_cost _ _ _).trans (close _ e ne sig)

end DeviceBinding.DateComparison
