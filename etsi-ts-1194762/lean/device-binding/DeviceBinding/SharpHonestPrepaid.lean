-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestSampled

/-! The finite private tape and the online sampled-key experiment have
the same report, key and log law. The adversary must be a single client
of public parameters. Its call bound is needed only at installed public
parameters. -/

namespace DeviceBinding.SharpDate.Honest.Online.Registration
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {Raw St Out : Type} (R : Registration Raw)

noncomputable def prepaid (s : ℕ) (attack : Parameters → OracleComp (SignerSpec Raw) Out) :
    ProbComp (BLSScalarˣ × Out × Log Raw) := do
  let key ← keys
  let p := R.parameters key
  Prod.mk key <$> bounded p key (R.policy p) s attack

theorem prepaid_law (s : ℕ) (attack : Parameters → OracleComp (SignerSpec Raw) Out)
    (bound : ∀ p, R.Installed p → IsQueryBoundP (attack p) (fun t => t.isRight = true) s) :
    R.prepaid s attack =ᵈ R.sampled attack := by
  apply EvalDistEq.bind_right
  intro key
  exact (bounded_law (R.parameters key) key _ s attack (bound _ (R.installed key))).map _

variable [DecidableEq Address] (client : Client Raw St) (k : Parameters → St → Table → ProbComp Out)

theorem prepaid_report (s : ℕ) (bound : ∀ p, R.Installed p →
    IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    R.prepaid s (runReport client k) =ᵈ (do
      let z ← R.beginRun client
      let y ← k (R.parameters z.1) z.2.1 z.2.2.1
      pure (z.1,y,z.2.2.2)) := by
  rw [← sampled_report]
  exact R.prepaid_law s _ (R.sampled_calls client k s bound)

theorem prepaid_exact (plan : Plan Raw) (coverage : ∀ p, R.Installed p → R.Covered plan p) :
    Pr{let z ← R.prepaid 1 (R.holderClient plan)}[R.Scored plan z] =
      (1 - fee) ^ 3 := by
  rw [(R.prepaid_law 1 (R.holderClient plan) (fun p _ => R.holder_calls plan p)).prEvent_eq]
  exact R.sampled_exact plan coverage

theorem prepaid_failure (plan : Plan Raw) :
    Pr{let z ← R.prepaid 1 (R.holderClient plan)}[¬ R.Scored plan z] ≤
      Pr{let key ← keys}[¬ R.Covered plan (R.parameters key)] +
        3 / (blsOrder : ℝ≥0∞) := by
  rw [(R.prepaid_law 1 (R.holderClient plan) (fun p _ => R.holder_calls plan p)).prEvent_eq]
  exact R.sampled_bound plan

end DeviceBinding.SharpDate.Honest.Online.Registration
