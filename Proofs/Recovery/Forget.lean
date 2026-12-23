-- SPDX-License-Identifier: Apache-2.0
import Spec.Presentation.Installation

namespace Proofs
open Spec ENNReal

/-- Restrict a reader already qualified for the retained subsystem.
Eligibility of its lifted client is an independent obligation. -/
theorem forgetKnowledge {P J : Game} (f : Forget P J) (sound : f.Sound)
    (eligible : ∀ T p, P.eligible T p → J.eligible T (f.lift T p))
    {ε : ℝ≥0∞} (earlier : J.Knowledge ε) : P.Knowledge ε := by
  intro T p allow
  obtain ⟨e,he,bound⟩ := earlier T _ (eligible T p allow)
  obtain ⟨allowed,le⟩ := sound T p e he
  exact ⟨_,allowed,le.trans bound⟩

end Proofs
