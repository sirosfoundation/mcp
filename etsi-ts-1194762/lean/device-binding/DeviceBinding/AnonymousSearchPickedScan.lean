-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchPickedAccountability
import DeviceBinding.AnonymousBaseByteForgery

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript
open MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryCommon ENNReal
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
variable {L limbs N honest controlled S T U V : Nat} {Nonce State : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs) (p : Profile) (valid : base.transfer.Valid)
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled
variable (admit : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "fit" => valid.challengeMax.trans (by decide : 128 ≤ 256)

/-- This public projection submits the physical SHAKE sibling chosen by
the registered picker and the original acceptance on the oldest row. -/
noncomputable def evidencePair (S T U V : Nat) (e : E) :
    Option (PhysicalPair BlsG1 (SelectedOutput base) L limbs base.transfer.reps) := do
  let z ← pickRegistered base p fit admit S T U V e.rows
  let accepted ← e.original.accepted
  let original ← z.original.1.parsed
  let sibling ← z.shake.bind fun leg => leg.2.1.parsed
  pure ⟨accepted,original,sibling⟩

theorem evidencePair_selected (e : E) (accepted : RetainedAcceptance BlsG1 L limbs)
    (z : PickedRows (LayoutRow base × WalletLog honest) p limbs S T U V) (a b : Obs)
    (read : e.original.accepted = some accepted)
    (selected : pickRegistered base p fit admit S T U V e.rows = some z)
    (ha : z.original.1.parsed = some a) (hb : (z.shake.bind fun leg => leg.2.1.parsed) = some b) :
    evidencePair base I schema p valid admit S T U V e = some ⟨accepted,a,b⟩ := by
  simp only [evidencePair,selected,read,ha,hb,Option.bind_some,bind,pure]

variable [SampleableType Nonce]
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (encode : Nonce → ByteArray) (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
local notation "program" => registeredReplayClient base I v parsed req source schema choose pre encode wallet p
local notation "project" => evidencePair base I schema p valid admit

noncomputable def pickedPairProducer (S T U V : Nat) : PairProducer honest BlsG1 (SelectedOutput base) L limbs base.transfer.reps :=
  fun pub => (fun result => result.bind (project S T U V)) <$> program S T U V pub

local notation "producer" => pickedPairProducer base I v parsed req source schema p valid admit choose pre encode wallet
/-- Each trial has precisely the registered client's full native per-key log.
All keys are scanned for a candidate against the ordinary hash at the
encoded original-message address and the challenger's own history. -/
theorem pickedScanTrial (S T U V : Nat) (keys : Fin honest → EnrollmentSecret) :
    scanTrial (profile := p) base.pedersen v valid keys (basePairProducer (producer S T U V)) = (do
      let pub := honestPublicKey ∘ keys
      let (e,logs) ← MultiUser.run keys (program S T U V pub) (fun _ => [])
      match e.bind (project S T U V) with
      | none => pure false
      | some pair =>
        let digest ← raw (replayAddress 0 pair.accepted.view.target.message)
        pure (decide (pair.accepted.digest = digest) &&
          (physicalForgery (profile := p) base.pedersen v valid pub (baseAcceptance pair.accepted)
            pair.original pair.sibling logs).isSome)) := by
  simp only [scanTrial,basePairProducer,pickedPairProducer,MultiUser.run,simulateQ_map,StateT.run_map,bind_map_left]
  apply bind_congr
  rintro ⟨e,logs⟩
  cases h : e.bind (project S T U V) <;> rfl

theorem pickedScanAdvantage (S T U V : Nat) :
    Pr{let won ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (scanProgram (profile := p) base.pedersen v valid (basePairProducer (producer S T U V))) (fun _ => none))}[won = true] =
      advantage (scanClient (profile := p) base.pedersen v valid (basePairProducer (producer S T U V))) :=
  baseScan_advantage base.pedersen v valid (producer S T U V)

end DeviceBinding.AnonymousEnrollment.Search
