-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiExposure
import Socket.Credential.MultiDelay

/-! Composition of the two comparisons. A final continuation receives
only the terminal output and the scorer's successful ledger. -/
namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal Session
variable {n : ℕ} {M R Q Y A B : Type}

theorem comparison (sign : M → ProbComp (Option R)) (draw : M → ProbComp R)
    (grant : M → ProbComp Bool) (present : M → Option R → Q → ProbComp Y)
    (mock : M → Q → ProbComp Y) (price : M → Q → ℝ≥0∞)
    (admit ready : M → Prop) (δ : ℝ≥0∞)
    (splitLaw : ∀ m, admit m ∧ ready m → sign m =ᵈ mixture draw grant m)
    (refusal : ∀ m, admit m ∧ ready m → tv (sign m) (some <$> draw m) ≤ δ)
    (p : Tree n M R Q Y A (fun _ => none)) (s c : ℕ)
    (hp : permits admit ready p) (h : budget p s c)
    (post : A → Prop) (d : ℝ≥0∞) (hs : safe sign present mock price post p d)
    (finish : A → List M → ProbComp B) :
    tv (delayed sign grant mock finish p [])
      (play sign present (fun z l => finish z (entitled l)) p (fun _ => none) []) ≤
        (c : ℝ≥0∞) * δ + charge sign present price p (fun _ => none) := by
  let : MeasurableSpace B := ⊤
  exact (measureETVDist_triangle _ _ _).trans (add_le_add
    (deferred sign draw grant mock finish admit ready δ splitLaw refusal p s c hp h)
    (exposure sign present mock price post _ p (fun _ => none) [] d hs (initial sign)))

end Socket.Credential.MultiUser.Tree
