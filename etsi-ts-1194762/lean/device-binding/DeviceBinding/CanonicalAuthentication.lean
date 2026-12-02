-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalApplication
import DeviceBinding.CanonicalLateWin
import DeviceBinding.P256Order
import DeviceBinding.SigningAverage
import Socket.Proofs.Joint

/-! # Original presentation authentication for one enrolled device

The target game is scoped to one registered device key. The application supplies a
trusted lookup of successful original credential issuances and the signed values of
the corresponding record. Looking up an issuance and recovering the same
credential are separate conditions: the second is an attribution condition on the
game event. Core signature validity alone allows any valid credential of the issuer.
-/

namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 1024

/-- A successful issuance identifies the exact signed credential values and the
    enrolled P-256 point encoded by the issued device limbs. -/
structure PresentationIssuance (L : Nat) where
  publicKey : P256Point
  domain : BLSScalar
  messages : Fin L → BLSScalar

/-- The selected values of a signed vector, in the fixed EV-3 order. -/
def issuedDeviceValues {L : Nat} (wire : List Nat) (indexes : List (Fin L))
    (messages : Fin L → BLSScalar) : List Nat :=
  wire.map fun i => ((indexes.map messages).getD i 0).val

theorem wiredDeviceLimbValues_eq_issued {L : Nat} (wire : List Nat) (openings : DeviceOpenings)
    (indexes : List (Fin L)) (messages : Fin L → BLSScalar)
    (hopen : openings.map Prod.fst = indexes.map messages) :
    wiredDeviceLimbValues wire openings = issuedDeviceValues wire indexes messages := by
  unfold wiredDeviceLimbValues issuedDeviceValues
  rw [← hopen]
  apply List.map_congr_left
  intro i _
  congr 1
  exact (List.getD_map (l := openings) (d := (0, 0)) Prod.fst).symm

/-- The original application's issuance attribution is evaluated only on the original
    output. The log contains successful issuances for the chosen issuer and schema.
    The lookup is supplied by the target game. -/
structure PresentationEnrollment (Out : Type) (L width : Nat) (Q : P256Point) where
  enrollment : DeviceEnrollment width Q
  successful : List (PresentationIssuance L)
  lookup : Out → Option (PresentationIssuance L)

namespace CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (device : CanonicalDevicePort codec Out) (scalar : Fin 3 → ScalarVerifierPort Out)
variable (messageHash : ByteArray → P256Scalar) (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "Output" => Out × (Fin 4 → Answer)
local notation "LoggedOutput" => Output × Signing.Log P256Scalar ByteArray
/-- Proofs selected by the four-slot scheduler. -/
abbrev ReplayProofAt (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
    (scalar : Fin 3 → ScalarVerifierPort Out) (profile : Profile) :=
  (i : Fin 4) → Proof (profile := profile) codec scalar i

local notation "ReplayProof" => ReplayProofAt codec scalar profile
local notation "S" => setting (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins

variable {Q : P256Point}

/-- The original lookup identifies a recorded issuance to precisely the challenged
    device key. Its signed values select the issued coordinates at the original
    statement's committed indexes and the checked EV-3 positions. -/
def PresentationAttributed (records : PresentationEnrollment Out L cfg.bx Q) (o : Out) : Prop :=
  ∃ r, records.lookup o = some r ∧ r ∈ records.successful ∧ r.publicKey = Q ∧
    r.domain = core.domain ((scalar 0).statement o) ∧
    issuedDeviceValues (deviceWire codec) (core.committedIndexes ((scalar 0).statement o)) r.messages =
      records.enrollment.issuedLimbs

/-- The signing game's original target uses the original message bytes and the original
    parsed K, with an explicit guard for registration, attribution, and original freshness. -/
def PresentationEligible (records : PresentationEnrollment Out L cfg.bx Q) (schemaWidth : Nat)
    (base : LoggedOutput) : Prop :=
  DeviceRegistrationMatches schemaWidth limbs codec.request.params profile cfg ∧
    PresentationAttributed (codec := codec) scalar pg core records base.1.1 ∧
    Signing.MessageFresh base.2 (signingTarget device base.1.1).message

/-- The raw target comes from the original output before any replay. -/
noncomputable def presentationRawTarget (base : LoggedOutput) : Signing.LateTarget P256Point ByteArray :=
  signingTarget device base.1.1

/-- Target callback for the original pass of the signing client. Ineligible outputs
    yield no target. The original log is later identified with the physical signing log. -/
noncomputable def presentationTarget (records : PresentationEnrollment Out L cfg.bx Q) (schemaWidth : Nat)
    (base : LoggedOutput) : Option (Signing.LateTarget P256Point ByteArray) := by
  classical
  exact if PresentationEligible device scalar pg core records schemaWidth base then
    some (presentationRawTarget device base) else none

/-- Recover exactly the signature part of the selected fourth-slot result. -/
noncomputable def presentationRecover (retained : Option (LoggedOutput × ReplayProof)) :
    Option (Signing.Signature P256Scalar) :=
  retained.bind fun (base, π₂) =>
    (selectedDeviceResult device scalar p256_order_annihilates messageHash pg GT HT ok core plugins base.1
      π₂).getLeft?.map Prod.snd

/-- The bad event uses the actual selected core and device results and checks the concrete
    key exposure, generator relation, or collision witness they contain. -/
def PresentationBad (k : I.K) (retained : Option (LoggedOutput × ReplayProof)) : Prop :=
  ∃ base π₂, retained = some (base, π₂) ∧
    selectedSigningBreak device scalar p256_order_annihilates messageHash pg GT HT ok core plugins k base.1 π₂

/-- A separate attribution condition on the target event: any recovered core signature
    comes from the very credential identified by the original issuance lookup.
    Validity under the issuer key does not establish this relation. -/
def PresentationRecoveredFrom (records : PresentationEnrollment Out L cfg.bx Q)
    (base : LoggedOutput) (π₂ : ReplayProof) : Prop :=
  ∀ r ops m A e, records.lookup base.1.1 = some r →
    (X).coreRes base.1 (π₂ 0) = .sig ops m A e → m = r.messages

variable [DecidableEq G1] [DecidableEq Tom]

/-- From the actual compatible pair, derive joint meaning and transfer the extracted
    and wired signature to the enrolled public point. The target-side attribution
    ties recovered core messages to the successful issuance chosen before replay. -/
theorem presentation_originalWin_or_bad
    (coreDecoded : ∀ o, ok o = true → core.commitments ((scalar 0).statement o) =
      List.ofFn (DeviceCanonicalCodecs.Stmt.decoded codec (device.statement o)).coreCommitments)
    (scalarWired : ∀ o, ok o = true → ∀ i : Fin 2,
      (∀ b ∈ (plugins i).wire o, b < (core.commitments ((scalar 0).statement o)).length) ∧
        (plugins i).meaning.commits ((scalar i.succ).statement o) =
          ((plugins i).wire o).map (fun b => (core.commitments ((scalar 0).statement o)).getD b 0))
    (k : I.K) (records : PresentationEnrollment Out L cfg.bx Q) (schemaWidth : Nat)
    (base : LoggedOutput) (π₂ : ReplayProof) (retained : Option (LoggedOutput × ReplayProof))
    (originalLog allLog : Signing.Log P256Scalar ByteArray)
    (hretained : retained = some (base, π₂)) (hlog : base.2 = originalLog)
    (hok : (S).ok base.1 = true) (hpk : (X).pkOf ((S).stmt 0 base.1) = I.pk k)
    (hpair : CompatPairs (Signing.loggedSetting S) (X).slot base π₂)
    (heligible : PresentationEligible device scalar pg core records schemaWidth base)
    (hrecovered : PresentationRecoveredFrom device scalar messageHash pg GT HT ok core plugins records base π₂) :
    let _ := p256ScalarModule p256_order_annihilates
    Signing.LateOriginalWin p256XModOrder p256Generator Q messageHash
      ⟨presentationTarget device scalar pg core records schemaWidth base,
        presentationRecover device scalar messageHash pg GT HT ok core plugins retained, originalLog, allLog⟩ ∨
    PresentationBad device scalar messageHash pg GT HT ok core plugins k retained := by
  let _ := p256ScalarModule p256_order_annihilates
  dsimp only
  have hp := (Signing.loggedSetting_compatPairs S (X).slot base π₂).mp hpair
  have hjoint := jointMeaning X
    (socket_coreSound codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins)
    (socket_plugSound codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins)
    (socket_wired codec scalar device p256_order_annihilates messageHash pg GT HT ok core plugins
      coreDecoded scalarWired) k base.1 π₂ hok hpk hp
  obtain ⟨r, hr, _, _, _, hissued⟩ := heligible.2.1
  have henrolled : records.enrollment.matchesCore ((X).wire 2 base.1) ((X).coreRes base.1 (π₂ 0)) := by
    intro ops m A e he
    have hc := hjoint.1
    rw [he] at hc
    have hopen : ops.map Prod.fst = (core.committedIndexes ((scalar 0).statement base.1.1)).map m := hc.2.1
    rw [hrecovered r ops m A e hr he] at hopen
    exact (wiredDeviceLimbValues_eq_issued (deviceWire codec) ops _ r.messages hopen).trans hissued
  have hfresh : Signing.MessageFresh originalLog (signingTarget device base.1.1).message :=
    hlog ▸ heligible.2.2
  rcases selectedLateOriginalWin_or_break device scalar p256_order_annihilates messageHash pg GT HT ok core plugins
    k Q records.enrollment base.1 π₂ originalLog allLog hp hjoint henrolled hfresh with hwin | hbad
  · left
    simpa only [selectedLateOutcome, presentationTarget, ite_eq_left heligible, presentationRawTarget,
      presentationRecover, hretained, Option.bind] using hwin
  · exact Or.inr ⟨base, π₂, hretained, hbad⟩

end CanonicalFourSlot
end DeviceBinding
