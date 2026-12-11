-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSelectedPublicGames
import DeviceBinding.AnonymousRegisteredAnnotatedFamilyReach

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {L limbs N honest controlled : Nat} {State Nonce : Type}
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (schema : Schema L base.transfer.bx limbs) (encode : Nonce → AnnexVerifierNonce)
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat)
variable (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

/-- Public wins from the exact selected row; T3 retains the sampled table H. -/
def PublicSelectedWinsAt (table : ByteArray → BindingDigest) (k : I.K)
    (e : E) (z : PickedRows Row p limbs S T U V) (a : Obs) : Prop :=
  let orig := byteOriginal (fun n => (encode n).val) e.original
  let f := unexplainedForgeOutput base I v p S T U V z a
  let pubOut := registeredRelationOutput base I v schema p S T U V encode valid tomGT tomHT
    check (some e,(fun _ => [] : Logs honest))
  (SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) f.1 f.2.1 f.2.2 ∧
    f.1 ∉ RegisteredIssuer.successfulVectors orig.registry schema orig.issued) ∨
  unexplainedKeyOutput base I v p S T U V z a = I.sk k ∨
  IsGenRel (allGens v.core.sg base.pedersen) pubOut.1 ∨
  IsGenRel [tomGT,tomHT] pubOut.2.1 ∨
  IsGenRel (allGens v.core.sg base.pedersen) pubOut.2.2 ∨
  selectedCollision base.pedersen v (scheduledRound p) table parsed
    (pickedViews base p a ((z.shake.bind fun leg => leg.2.1.parsed).getD a) z) ∨
  collideAt table
    (bbsB0Address base.pedersen v ((z.bbs.bind fun leg => leg.2.1.parsed).getD a))
    (bbsB0Address base.pedersen v a)

/-- The residual on a report trace uses only its retained evidence, sampled key,
and sampled H. The selected row is constrained by the actual public picker. -/
def RegisteredAnnotatedPublicBreak
    (out : Option ((ByteArray → BindingDigest) × (I.K × E))) : Prop :=
  ∃ H k e z a, out = some (H,(k,e)) ∧
    pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z ∧ z.original.1.parsed = some a ∧
    PublicSelectedWinsAt base I v parsed schema encode p valid S T U V check H k e z a

/-- A public selected win is a residual event on that exact trace output. -/
theorem registeredAnnotatedPublicBreak_of_selected
    (out : Option ((ByteArray → BindingDigest) × (I.K × E)))
    (H : ByteArray → BindingDigest) (k : I.K) (e : E)
    (z : PickedRows Row p limbs S T U V) (a : Obs)
    (same : out = some (H,(k,e)))
    (picked : pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256))
      check S T U V e.rows = some z)
    (parsedRow : z.original.1.parsed = some a)
    (wins : PublicSelectedWinsAt base I v parsed schema encode p valid S T U V check H k e z a) :
    RegisteredAnnotatedPublicBreak base I v parsed schema encode p valid S T U V check out :=
  ⟨H,k,e,z,a,same,picked,parsedRow,wins⟩

end DeviceBinding.AnonymousEnrollment.Search
