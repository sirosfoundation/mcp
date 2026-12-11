-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchNativePicker
import DeviceBinding.AnonymousSearchPhysicalChecks

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {A : Type} {L limbs coreCount S T U V honest : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
local notation "Ix" => PhaseIndex limbs S T U V
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp (MultiUser.Ports honest) ByteArray)
variable (tape : TapeState) (reply : DigestReplies honest) (reads : List PrefixHashRead)
variable (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U)

/-- Compare the two observed SM bit arrays after the same registered root
has been checked. The public selector only inspects the retained rows. -/
def shakeMatch (a : Obs) (row : Option Obs) : Bool :=
  row.any fun b => check b && decide (b.binding = a.binding) &&
    decide ((observationWords p (fits.trans (by decide)) b).smBit ≠ (observationWords p (fits.trans (by decide)) a).smBit)

def nativeShake (c : Center) (a : Obs) (view : A → Option Obs) (rows : List A) : Option (Fin S × A) :=
  nativeTrial (fun i => (.inr (.inl (c.binding,i)) : PhaseIndex limbs S T U V))
    (fun z => shakeMatch base p fits check a (view z)) (taggedRows p c rows)

theorem memShakeChoice (c : Center) (i : Fin S) :
    (.inr (.inl (c.binding,i)) : Ix) ∈ choices p S T U V c := by simp [choices]

theorem observedShakeBits (sha : ByteArray → BindingDigest) (a : Obs)
    (fixed : a = fixedObservation (profile := p) base.pedersen v sha shake parsed a.output) :
    (observationWords p (fits.trans (by decide)) a).smBit = ShakeProjection.bitsEquiv (shake (ShakeProjection.address a.binding)) := by
  let d := selectedRoot base.pedersen v sha parsed a.output
  have root : a.binding = d := congrArg InnerDigestNative.Observation.binding fixed
  conv_lhs => rw [fixed]
  change (projectDeviceTuple p limbs base.transfer.reps base.transfer.bc _ (d,fixedVerifierWords sha shake p limbs base.transfer.reps d)).2.smBit = _
  rw [ShakeProjection.projectVerifier_smBit,root]

/-- At every fixed-table physical trial the boolean on two native bit arrays
is exactly the changed-word and same-root predicate of completeTrials. -/
theorem shakeMatch_eq (sha : ByteArray → BindingDigest) (a : Obs) (row : Option Obs) (k : BindingDigest)
    (word : Prefix128) (root : a.binding = k)
    (original : a = fixedObservation (profile := p) base.pedersen v sha shake parsed a.output)
    (actual : ∀ b, row = some b → b = fixedObservation (profile := p) base.pedersen v sha
      (Function.update shake (ShakeProjection.address k) word) parsed b.output) :
    shakeMatch base p fits check a row = (decide (word ≠ shake (ShakeProjection.address k)) && row.any check && decide (parsedRoot row = k)) := by
  have old := observedShakeBits base I v parsed p shake fits sha a original
  rw [root] at old
  cases row with
  | none => simp [shakeMatch]
  | some b =>
    by_cases same : b.binding = k
    · have new := observedShakeBits base I v parsed p (Function.update shake (ShakeProjection.address k) word) fits sha b (actual b rfl)
      rw [same,Function.update_self] at new
      have different : (ShakeProjection.bitsEquiv word ≠ ShakeProjection.bitsEquiv (shake (ShakeProjection.address k))) ↔
          word ≠ shake (ShakeProjection.address k) := not_congr ShakeProjection.bitsEquiv.injective.eq_iff
      simp only [shakeMatch,Option.any_some,old,new,root,same,parsedRoot,Option.map_some,Option.getD_some,decide_true,
        Bool.and_true,different]
      rw [Bool.and_comm]
    · simp [shakeMatch,root,parsedRoot,same]

theorem nativeShake_index (report : PhaseIndex limbs S T U V → A) (project : A → Option Obs)
    (center : A → Option Center) (c : Center) (a : Obs) (sha : ByteArray → BindingDigest) (words : Fin S → Prefix128)
    (accepted : center (report (.inl ())) = some c) (root : a.binding = c.binding)
    (original : a = fixedObservation (profile := p) base.pedersen v sha shake parsed a.output) :
    let q := fun i : Fin S => (.inr (.inl (c.binding,i)) : PhaseIndex limbs S T U V)
    let rows := evalCollect report (selectOriginal center p S T U V) ((choices (limbs := limbs) p S T U V c).length+1) 0 []
    (∀ i b, project (report (q i)) = some b → b = fixedObservation (profile := p) base.pedersen v sha
      (Function.update shake (ShakeProjection.address c.binding) (words i)) parsed b.output) →
    nativeShake (T := T) (U := U) (V := V) base p fits check c a project rows =
      (firstPassing (fun i => decide (words i ≠ shake (ShakeProjection.address c.binding)) &&
        (project (report (q i))).any check && decide (parsedRoot (project (report (q i))) = c.binding)) id).map
        (fun i => (i,report (q i))) := by
  intro q rows actual
  have law := nativeTrial_exact report center p c accepted q (memShakeChoice p c)
    (fun z => shakeMatch base p fits check a (project z))
  dsimp only at law
  change nativeTrial q _ (taggedRows p c rows) = _
  rw [law]
  congr 2
  funext i
  exact shakeMatch_eq base I v parsed p shake fits check sha a _ c.binding _ root original (actual i)

end DeviceBinding.AnonymousEnrollment.Search
