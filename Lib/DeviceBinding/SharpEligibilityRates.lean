-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCommonGatedRate
import DeviceBinding.SharpCommonRates
import DeviceBinding.SharpCommonAuditProjection
import DeviceBinding.SharpEligibilityKeys
import DeviceBinding.SharpCommonForcedStop

/-! Exact unconditional rates for the actual two-call audit. Eligibility
is evaluated at each installed key. If either call cannot succeed then
the ledger still contains both attempts. The audit starts from empty. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Privacy.Sampled (Scope Inputs)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

theorem rates (ok : AdmittedWhenSignable R i j s) (side : Bool) :
    Pr{let z ← sampleAudit s R i j side}[ReachedWith (fun _ => True) z.1] =
      mass R i j * (1 - fee) ^ 2 ∧
    Pr{let z ← sampleAudit s R i j side}[ReachedWith Passed z.1] =
      mass R i j * (1 - fee) ^ 4 ∧
    Pr{let z ← sampleAudit s R i j side}[Complete z] =
      mass R i j * ((1 - fee) ^ 4 * Replay.HonestRun.hitRate) := by
  let gate (k : BLSScalarˣ) := BothSignable R i j (R.parameters k)
  let run := auditAtKey s R i j side
  have yes (k : BLSScalarˣ) (can : gate k) :
      Pr{let z ← run k}[ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
      Pr{let z ← run k}[ReachedWith Passed z.1] = (1 - fee) ^ 4 ∧
      Pr{let z ← run k}[Complete z] = (1 - fee) ^ 4 * Replay.HonestRun.hitRate := by
    let p := R.parameters k
    have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := R.cyclic
    obtain ⟨hl,hr⟩ := ok p (R.installed k) can
    have live := live_rates p (s.range p) s.hash cyc k (R.policy p)
      (holderAt i p) (holderAt j p) (s.nonce p) (fun _ => none) (R.setup k) hl hr side
    have proj := auditReal_project p (s.range p) s.hash cyc k (R.policy p)
      (holderAt i p) (holderAt j p) (s.nonce p) side
    simp only [← proj.prEvent_eq,prEvent_map] at live
    exact ⟨live.1,live.2,audit_rate p (s.range p) s.hash cyc k (R.policy p)
      (holderAt i p) (holderAt j p) (s.nonce p) (R.setup k) hl hr side⟩
  have no (k : BLSScalarˣ) (fail : ¬ gate k) :
      Pr{let z ← run k}[ReachedWith (fun _ => True) z.1] = 0 ∧
      Pr{let z ← run k}[ReachedWith Passed z.1] = 0 ∧
      Pr{let z ← run k}[Complete z] = 0 := by
    let p := R.parameters k
    exact forced_rates p (s.range p) s.hash R.cyclic k (R.policy p)
      (holderAt i p) (holderAt j p) (s.nonce p) side (forced p R i j k fail)
  rw [sampleAudit_law]
  exact ⟨gated_rate keys run gate (fun z => ReachedWith (fun _ => True) z.1) _
      (fun k h => (yes k h).1) (fun k h => (no k h).1),
    gated_rate keys run gate (fun z => ReachedWith Passed z.1) _
      (fun k h => (yes k h).2.1) (fun k h => (no k h).2.1),
    gated_rate keys run gate Complete _
      (fun k h => (yes k h).2.2) (fun k h => (no k h).2.2)⟩

end DeviceBinding.SharpDate.Honest.Online.Common.Eligibility
