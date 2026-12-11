-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredFailureSplit

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open scoped Classical

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)

local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
local notation "client" => registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V
local notation "fresh" => completedHonestFresh base I v schema encode p valid S T U V check

/-- Probability plumbing for a same-run witness split. The caller must provide
concrete forgery and physical replay-point events and prove the pointwise cover
on the actual registered evidence support. -/
theorem completedHonestFresh_le_forgery_add_replay
    (forge replay : Option E × Logs honest → Prop)
    (cover : ∀ z ∈ support client, fresh z → forge z ∨ replay z)
    (replayBound : ENNReal)
    (collision : Pr{let z ← client}[replay z] ≤ replayBound) :
    Pr{let z ← client}[fresh z] ≤
      Pr{let z ← client}[forge z] + replayBound := by
  have split : Pr{let z ← client}[fresh z] ≤ Pr{let z ← client}[forge z ∨ replay z] :=
    prEvent_mono_of_support client fresh (fun z => forge z ∨ replay z) cover
  exact split.trans ((prEvent_or_le client forge replay).trans (add_le_add le_rfl collision))


/-- The selected issuer and opening checks can produce a third, concrete
break event. This lemma charges its probability once, separately from the
physical full-log replay point. -/
theorem completedHonestFresh_le_forgery_add_replay_add_break
    (forge replay namedBreak : Option E × Logs honest → Prop)
    (cover : ∀ z ∈ support client, fresh z → (forge z ∨ replay z) ∨ namedBreak z)
    (replayBound breakBound : ENNReal)
    (collision : Pr{let z ← client}[replay z] ≤ replayBound)
    (breaks : Pr{let z ← client}[namedBreak z] ≤ breakBound) :
    Pr{let z ← client}[fresh z] ≤
      (Pr{let z ← client}[forge z] + replayBound) + breakBound := by
  calc
    Pr{let z ← client}[fresh z] ≤
        Pr{let z ← client}[(forge z ∨ replay z) ∨ namedBreak z] :=
      prEvent_mono_of_support client fresh (fun z => (forge z ∨ replay z) ∨ namedBreak z) cover
    _ ≤ Pr{let z ← client}[forge z ∨ replay z] + Pr{let z ← client}[namedBreak z] :=
      prEvent_or_le client (fun z => forge z ∨ replay z) namedBreak
    _ ≤ (Pr{let z ← client}[forge z] + Pr{let z ← client}[replay z]) +
          Pr{let z ← client}[namedBreak z] :=
      add_le_add (prEvent_or_le client forge replay) le_rfl
    _ ≤ (Pr{let z ← client}[forge z] + replayBound) + breakBound :=
      add_le_add (add_le_add le_rfl collision) breaks

end DeviceBinding.AnonymousEnrollment.Search
