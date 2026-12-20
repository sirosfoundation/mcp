-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpEligibilityRates
import DeviceBinding.SharpPriorSample
import DeviceBinding.SharpPriorRealRate
import DeviceBinding.SharpPriorRefusal

/-! Exact sample rates when each installed issuer has its own prior.
A forced refusal contributes zero to all three events. The completion
rate uses a test on the unfiltered ordinary presentation, retaining the
actual nonce, packet and table at that issuer. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open OracleComp OracleSpec ENNReal
open Privacy.Sampled (Scope Inputs)
open Eligibility (BothSignable AdmittedWhenSignable mass forced)
open Replay.HonestRun (hitRate)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address] (s : Scope) (R : Registration Raw) (i j : Inputs Raw)

theorem rates (ok : AdmittedWhenSignable R i j s) (side : Bool) :
    Pr{let z ← sampleAudit s R i j side}[ReachedWith (fun _ => True) z.1] =
      mass R i j * (1 - fee) ^ 2 ∧
    Pr{let z ← sampleAudit s R i j side}[ReachedWith Passed z.1] =
      mass R i j * (1 - fee) ^ 4 ∧
    Pr{let z ← sampleAudit s R i j side}[Complete z] =
      Pr{let z ← sampled s R i j side}[FreshView s.hash z] * hitRate := by
  let gate (k : BLSScalarˣ) := BothSignable R i j (R.parameters k)
  let run := auditAtKey s R i j side
  have yes (k : BLSScalarˣ) (can : gate k) :
      Pr{let z ← run k}[ReachedWith (fun _ => True) z.1] = (1 - fee) ^ 2 ∧
      Pr{let z ← run k}[ReachedWith Passed z.1] = (1 - fee) ^ 4 ∧
      Pr{let z ← run k}[Complete z] = Pr{let z ← run k}[FreshView s.hash z.1] * hitRate := by
    let p := R.parameters k
    have cyc : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) := R.cyclic
    obtain ⟨hl,hr⟩ := ok p (R.installed k) can
    have live := live_rates p (s.range p) s.hash cyc k (R.policy p)
      (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) (R.setup k) hl hr side
    have proj := auditReal_project p (s.range p) s.hash cyc k (R.policy p)
      (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) side
    simp only [← proj.prEvent_eq,prEvent_map] at live
    exact ⟨live.1,live.2,audit_rate p (s.range p) s.hash cyc k (R.policy p)
      (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) (R.setup k) hl hr side⟩
  have no (k : BLSScalarˣ) (fail : ¬ gate k) :
      Pr{let z ← run k}[ReachedWith (fun _ => True) z.1] = 0 ∧
      Pr{let z ← run k}[ReachedWith Passed z.1] = 0 ∧
      Pr{let z ← run k}[Complete z] = Pr{let z ← run k}[FreshView s.hash z.1] * hitRate := by
    let p := R.parameters k
    have stopped {z} (hz : z ∈ support (run k)) : z.1.2 = none ∧ ¬ Complete z := by
      have h := Privacy.SameDateShow.Prior.forced_zero p (s.range p) s.hash R.cyclic k
        (R.policy p) (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) side
        (forced p R i j k fail) hz
      exact ⟨h.1,h.2.2.2.2⟩
    have off (test : Privacy.Full → Prop) : Pr{let z ← run k}[ReachedWith test z.1] = 0 := by
      rw [prEvent_eq_zero_iff]
      intro z hz
      simp [ReachedWith,(stopped hz).1]
    have miss : Pr{let z ← run k}[FreshView s.hash z.1] = 0 := by
      rw [prEvent_eq_zero_iff]
      intro z hz
      simp [FreshView,(stopped hz).1]
    refine ⟨off _,off _,?_⟩
    rw [miss,zero_mul,prEvent_eq_zero_iff]
    exact fun _ hz => (stopped hz).2
  rw [← (sampleAudit_project s R i j side).prEvent_eq,prEvent_map,sampleAudit_law]
  refine ⟨gated_rate keys run gate (fun z => ReachedWith (fun _ => True) z.1) _
      (fun k h => (yes k h).1) (fun k h => (no k h).1),
    gated_rate keys run gate (fun z => ReachedWith Passed z.1) _
      (fun k h => (yes k h).2.1) (fun k h => (no k h).2.1),
    scaled_bind keys run run Complete (fun z => FreshView s.hash z.1) hitRate ?_⟩
  intro k
  by_cases can : gate k
  · exact (yes k can).2.2
  · exact (no k can).2.2

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
