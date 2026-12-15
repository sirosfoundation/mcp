-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1AdaptiveTwoCredential
import DeviceBinding.G1SampleSimulator

/-! # Reuse of one auxiliary issuer sample over an adaptive history

The complete trace law and the support of requests used by the
eligibility test agree with those of the exponent-based simulator.
The sample is shared, and every presentation uses fresh coins. -/

namespace DeviceBinding.BbsVectorPrivacy.IssuerSample

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L : ℕ}

/-- A source of an auxiliary pair, as in Tessaro and Zhu §5.2. The
signature and full vector here may be from an independent credential
of the issuer. The simulator receives only the resulting pair. -/
def ofSignature (sg : Socket.SigGens G L) (d : F) (m : Fin L → F)
    (A : Nonzero G) (e : F) : IssuerSample G :=
  ⟨A, Socket.Bm sg d m - e • A.val⟩

theorem ofSignature_valid (sg : Socket.SigGens G L) (d : F) (m : Fin L → F)
    (A : Nonzero G) (e x : F) (sig : Socket.SigEq sg d x m A.val e) :
    (ofSignature sg d m A e).Valid x := by
  change Socket.Bm sg d m - e • A.val = x • A.val
  rw [← sig.2, add_smul, add_sub_cancel_right]

end DeviceBinding.BbsVectorPrivacy.IssuerSample

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G2 Socket OracleComp OracleSpec ENNReal MeasureTheory BbsVectorPrivacy

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

variable {S R Y Device : Type}

theorem run_kernel_congr (left right : Kernel R Y Device)
    (h : ∀ r tab, left r tab =ᵈ right r tab) (steps : List (Step S R Y Device))
    (state : S) (table : Table Device) :
    run left steps state table =ᵈ run right steps state table := by
  induction steps generalizing state table with
  | nil => exact EvalDistEq.rfl
  | cons step rest ih =>
    rw [run, run]
    refine EvalDistEq.rfl.bind fun q => (h q.1 q.2.2).bind fun z => ?_
    exact (ih (step.observe q.2.1 q.1 z) z.2).bind_left _

/-- Switching simulators does not strengthen the pathwise premises. -/
theorem onPath_kernel_congr (left right : Kernel R Y Device)
    (h : ∀ r tab, left r tab =ᵈ right r tab) (good : Step S R Y Device → R → Prop)
    (steps : List (Step S R Y Device)) (state : S) (table : Table Device) :
    OnPath left good steps state table ↔ OnPath right good steps state table := by
  induction steps generalizing state table with
  | nil => rfl
  | cons step rest ih =>
    rw [OnPath, OnPath]
    refine forall_congr' fun q => forall_congr' fun _ => ?_
    rw [support_eq_of_evalDistEq (h q.1 q.2.2)]
    exact and_congr_right fun _ => forall_congr' fun z => forall_congr' fun _ => ih _ _

namespace Family
variable {limbs L : Nat} {cfg : TransferConfig} (f : Family R limbs L cfg)
local notation "Sample" => IssuerSample BlsG1

noncomputable def sampleSim (t : Sample) : Kernel R Visible (Reply limbs cfg) :=
  fun r table => (f.pub r).sampleSimulatorAfter table t

/-- The trace includes the observer state, all requests, both tables per
request, the serialized bytes or abort, and the final table. -/
theorem sampleRun_law (t : Sample) (x : BLSScalar) (valid : t.Valid x)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg) :
    run (f.sampleSim t) steps state table =ᵈ run (f.sim x) steps state table :=
  run_kernel_congr _ _ (fun r tab => (f.pub r).sampleSimulatorAfter_law tab t x valid)
    steps state table

theorem sampleRun_consistent (t : Sample)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg)
    {out} (ho : out ∈ support (run (f.sampleSim t) steps state table)) :
    Consistent table out.1 out.2.2 :=
  run_consistent (f.sampleSim t) (fun r tab _ h => (f.pub r).sampleSimulatorAfter_extends tab t h)
    steps state table ho

theorem sampleOnPath_iff (t : Sample) (x : BLSScalar) (valid : t.Valid x)
    (good : Step S R Visible (Reply limbs cfg) → R → Prop)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg) :
    OnPath (f.sampleSim t) good steps state table ↔ OnPath (f.sim x) good steps state table :=
  onPath_kernel_congr _ _ (fun r tab => (f.pub r).sampleSimulatorAfter_law tab t x valid)
    good steps state table

/-- One consistent pair suffices for the whole adaptive sequence. The
eligibility premise still requires the same honest registered issuer,
per-request admission, disclosures and public scoped pseudonym. -/
theorem adaptivePrivacyFromSample (w : PrivateCredential L) (x : BLSScalar) (bp : BlsG2)
    (t : Sample) (valid : t.Valid x) (hHT : tomHT ≠ 0) (entries : 0 < limbs * cfg.reps)
    (steps : List (Step S R Visible (Reply limbs cfg))) (state : S) (table : MixedTable limbs cfg)
    (path : OnPath (f.sampleSim t) (f.Eligible w x bp) steps state table)
    (prior : PriorAddresses) (cover : prior.Covers table) :
    viewDistance (run (f.real w) steps state table) (run (f.sampleSim t) steps state table) ≤
      cumulativeLoss steps (scalarCount prior) prior.device.length := by
  let : MeasurableSpace (Result S R Visible (Reply limbs cfg)) := ⊤
  have law := f.sampleRun_law t x valid steps state table
  have good := (f.sampleOnPath_iff t x valid _ steps state table).mp path
  exact (measureETVDist_congr EvalDistEq.rfl law).trans_le
    (f.adaptivePrivacy w x bp hHT entries steps state table good prior cover)

end Family
end DeviceBinding.AcceptedTranscript.G1.Adaptive
