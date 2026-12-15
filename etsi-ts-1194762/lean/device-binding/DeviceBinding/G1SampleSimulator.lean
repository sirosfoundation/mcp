-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1IssuerSample
import DeviceBinding.G1PriorRegression

/-! # Four-entry simulation from one auxiliary BBS pair

Use the rerandomization of Tessaro and Zhu §5.2 inside the registered
four-stage simulator. The same pair can be used for any covered initial
table. Its validity is an extra premise, not a feature of the issuer's
ordinary public verification key. -/

namespace DeviceBinding.AcceptedTranscript
open BbsVectorPrivacy CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

variable {L N U k : Nat}
local notation "Sample" => IssuerSample BlsG1

namespace G2.BbsPublic
variable (p : BbsPublic L N U) {Device : Type}

/-- Retain the original query if the responses fail. No query is entered
when the raw fixed-challenge attempt has no first message. -/
private noncomputable def sampleProgram (cache : Cache Key (FieldWord × Device))
    (reply : FieldWord × Device)
    (attempt : Option (Announcements BlsG1 N) × Option (Masks BLSScalar U N)) :
    Option (BbsStageOutput L N) × Cache Key (FieldWord × Device) :=
  match attempt.1 with
  | none => (none, cache)
  | some a =>
    (attempt.2.map (fun z => (p.fields a, responseProof (scalarAnswer reply.1) z)),
      Function.update cache (p.key a) (some reply))

variable [SampleableType Device]

private noncomputable def freshFromSample (t : Sample) :
    ScalarRun Device (Option (BbsStageOutput L N)) := fun cache => do
  let reply ← $ᵗ (FieldWord × Device)
  p.sampleProgram cache reply <$> rawSampleSim p.statement t (scalarAnswer reply.1)

noncomputable def stageFromSample (t : Sample) :
    ScalarRun Device (Option (BbsStageOutput L N)) := by
  classical
  exact if ∀ j, p.statement.commitments j ≠ 0 then p.freshFromSample t else pure none

theorem stageFromSample_law (t : Sample) (base : Nonzero BlsG1) (x : BLSScalar)
    (valid : t.Valid x) (cyclic : Function.Surjective (fun a : BLSScalar => a • base.val))
    (cache : Cache Key (FieldWord × Device)) :
    ((p.stageFromSample t).run cache) =ᵈ ((p.stageSim base x).run cache) := by
  classical
  by_cases ok : ∀ j, p.statement.commitments j ≠ 0
  · rw [stageFromSample, stageSim, ite_eq_left ok, ite_eq_left ok]
    unfold StateT.run freshFromSample freshSim
    refine EvalDistEq.rfl.bind fun reply => ?_
    exact (rawSampleSim_law p.statement t base x (scalarAnswer reply.1) valid cyclic).map
      (p.sampleProgram cache reply)
  · rw [stageFromSample, stageSim, ite_eq_right ok, ite_eq_right ok]

end G2.BbsPublic

namespace G1
open G9
namespace RegisteredStagePublic

variable {Tom : Type} {cfg : TransferConfig} [AddCommGroup Tom] [Module TomScalar Tom]
  (p : RegisteredStagePublic L N U k Tom cfg)

noncomputable def fromSample (t : Sample) : ScalarRun p.DeviceReply (Option p.Output) :=
  fourAttempts (p.bbs.stageFromSample t) (fun _ => p.dateStage)
    (fun _ _ => p.pseudonymStage) (fun _ _ _ => p.deviceStage)

/-- Every downstream computation consumes precisely the same BBS-stage
observable, including the complete table on each abort branch. -/
theorem fromSample_law (t : Sample) (x : BLSScalar) (valid : t.Valid x)
    (cache : Cache Key (FieldWord × p.DeviceReply)) :
    (p.fromSample t).run cache =ᵈ (p.sim p.bbsBase x).run cache := by
  simp only [StateT.run, fromSample, sim, fourAttempts]
  exact (p.bbs.stageFromSample_law t p.bbsBase x valid p.dateCyclic.surjective cache).bind_left _

end RegisteredStagePublic

namespace PublicParameters
variable {limbs : Nat} {base : BbsEphRequest limbs N L}
variable {date : DateRangePortConfig N} {pm : PolynomialPseudonymPortConfig N k}
variable {ctx : RegisteredFrameContext base date pm} (pub : PublicParameters ctx U)

private noncomputable def bytesFromSample (start : MixedTable limbs base.transfer)
    (p : RegisteredStagePublic L N U k TomPoint base.transfer)
    (t : Sample) : ProbComp (WireObservation limbs base.transfer) := by
  classical
  exact if count : p.deviceContext.stmt.commitments.length = limbs then
    wireProjection ctx pub.nym count <$> (p.fromSample t).run (transportTable count start)
  else pure (none, start)

/-- The input consists of the registered public parameters (including
disclosures and pseudonym), an incoming table and one issuer sample. -/
noncomputable def sampleSimulatorAfter (start : MixedTable limbs base.transfer) (t : Sample) :
    ProbComp (WireObservation limbs base.transfer) :=
  keepHistory start <$> publicPreparation (N := N) base.pedersen (fun prepared =>
    match prepared with
    | none => pure (none, start)
    | some D => pub.bytesFromSample start (pub.stages D) t)

/-- Exact equality in distribution holds even before imposing the cover
assumptions needed for comparison with the real wallet. -/
theorem sampleSimulatorAfter_law (start : MixedTable limbs base.transfer) (t : Sample)
    (x : BLSScalar) (valid : t.Valid x) :
    pub.sampleSimulatorAfter start t =ᵈ pub.simulatorAfter start x := by
  classical
  unfold sampleSimulatorAfter simulatorAfter publicPreparation
  apply EvalDistEq.map
  refine EvalDistEq.rfl.bind fun u => ?_
  cases prepareCommitments (fun j => u j • base.pedersen.Y1) with
  | none => exact EvalDistEq.rfl
  | some D =>
    simp only [priorSimNext, priorSimBytes, bytesFromSample]
    by_cases count : (pub.stages D).deviceContext.stmt.commitments.length = limbs
    · simp only [dite_eq_left count]
      exact ((pub.stages D).fromSample_law t x valid (transportTable count start)).map _
    · simp only [dite_eq_right count]
      exact EvalDistEq.rfl

theorem sampleSimulatorAfter_extends (start : MixedTable limbs base.transfer) (t : Sample)
    {out} (ho : out ∈ support (pub.sampleSimulatorAfter start t)) : ExtendsTable start out.2 := by
  rw [sampleSimulatorAfter, support_map] at ho
  obtain ⟨z, _, rfl⟩ := ho
  exact keepHistory_extends start z

/-- On an empty table the sharper original loss is preserved. -/
theorem registeredPrivacyFromSample (w : PrivateCredential L) (x : BLSScalar)
    (t : Sample) (valid : t.Valid x) (disclosed : pub.disclosedMatches w)
    (nym : pub.nymMatches w) (admission : pub.admitted w x)
    (hHT : tomHT ≠ 0) (hEntries : 0 < limbs * base.transfer.reps) :
    viewDistance (pub.wallet w) (pub.sampleSimulatorAfter (fun _ => none) t) ≤
      preparationSamplerLoss N + pub.stageLoss := by
  let : MeasurableSpace (WireObservation limbs base.transfer) := ⊤
  have law := pub.sampleSimulatorAfter_law (fun _ => none) t x valid
  rw [simulatorAfter_empty] at law
  exact (measureETVDist_congr EvalDistEq.rfl law).trans_le
    (pub.registeredFourEntryPrivacy w x disclosed nym admission hHT hEntries)

theorem registeredPrivacyAfterFromSample (w : PrivateCredential L) (x : BLSScalar)
    (t : Sample) (valid : t.Valid x) (disclosed : pub.disclosedMatches w)
    (nym : pub.nymMatches w) (admission : pub.admitted w x)
    (hHT : tomHT ≠ 0) (hEntries : 0 < limbs * base.transfer.reps)
    (start : MixedTable limbs base.transfer) (prior : PriorAddresses) (cover : prior.Covers start) :
    viewDistance (pub.walletAfter start w) (pub.sampleSimulatorAfter start t) ≤
      preparationSamplerLoss N + pub.priorStageLoss prior := by
  let : MeasurableSpace (WireObservation limbs base.transfer) := ⊤
  exact (measureETVDist_congr EvalDistEq.rfl (pub.sampleSimulatorAfter_law start t x valid)).trans_le
    (pub.registeredFourEntryPrivacyAfter w x disclosed nym admission hHT hEntries start prior cover)

end PublicParameters
end G1
end DeviceBinding.AcceptedTranscript
