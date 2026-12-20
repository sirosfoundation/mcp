-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiResult

/-! No oracle that signs conditionally on success is required. The exact
public refusal law implies the ordinary-versus-conditional comparison. -/
namespace Socket.Credential.MultiUser
open OracleComp OracleSpec ENNReal Session
variable {M R : Type}

theorem refusalPrice (sign : M → ProbComp (Option R)) (draw : M → ProbComp R)
    (grant : M → ProbComp Bool) (m : M) (h : sign m =ᵈ Tree.mixture draw grant m) :
    tv (sign m) (some <$> draw m) ≤ Pr{let b ← grant m}[b = false] := by
  let : MeasurableSpace (Option R) := ⊤
  let : MeasurableSpace Bool := ⊤
  let g := fun (_ : Bool) => some <$> draw m
  let f := fun b : Bool => if b then some <$> draw m else pure none
  let c := fun b => Pr{let a ← (pure b : ProbComp Bool)}[a = false]
  have E : average (grant m) c = Pr{let b ← grant m}[b = false] := by
    have H := prEvent_bind_eq_lintegral_of_discrete (grant m) pure (fun a => a = false)
    rw [bind_pure] at H
    exact H.symm
  have K : tv (sign m) (some <$> draw m) = tv (grant m >>= f) (grant m >>= g) :=
    measureETVDist_congr h (EvalDistEq.bind_const _ _).symm
  rw [K,← E]
  refine (weighted (grant m) (grant m) f g c ?_).trans (by rw [same,zero_add])
  intro b _
  cases b
  · have hc : c false = 1 := by simp [c]
    rw [hc]
    exact measureETVDist_le_one _ _
  · change tv (some <$> draw m) (some <$> draw m) ≤ _
    rw [same]; exact zero_le

namespace Port.World
variable {P : Port} {n : ℕ} {S B : Type} (W : World P) (G : P.Game n S)

theorem publicComparison (t : ℕ) (small : W.small G.table t)
    (draw : P.Message → ProbComp P.Signature) (grant : P.Message → ProbComp Bool)
    (δ : ℝ≥0∞)
    (splitLaw : ∀ m, P.admit m ∧ P.ready m → W.sign m =ᵈ Tree.mixture draw grant m)
    (refusal : ∀ m, P.admit m ∧ P.ready m → Pr{let b ← grant m}[b = false] ≤ δ)
    (f : P.End S → List P.Message → ProbComp B) :
    tv (Tree.delayed W.sign grant W.mock f
          (compile G.steps (start P n G.first G.table G.cap)) [])
      (W.play G >>= fun z => f z.1 (entitled z.2)) ≤
        (G.cap.corruptions : ℝ≥0∞) * δ + W.exposure G :=
  W.transfer G t small draw grant δ splitLaw (fun m h =>
    (refusalPrice _ _ _ _ (splitLaw m h)).trans (refusal m h)) f

end Port.World
end Socket.Credential.MultiUser
