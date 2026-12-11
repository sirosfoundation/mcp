-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetCenter

/-! # Joint pre-nonce allowance for registered auxiliary raw addresses -/

namespace DeviceBinding.AnonymousEnrollment
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket ENNReal AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon AuxiliaryXmd

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def history (reads : List PrefixHashRead) : Cache := fun k => PrefixHashRead.shaAt k reads

/-- The selected device root's source is read from the checker log. The
nonce test concerns its actual byte message and is independent of its reply. -/
structure LoggedDeviceRoot (nonce : AnnexVerifierNonce) (after : List PrefixHashRead) where
  message : ByteArray
  tail : DeviceBindingTailBytes
  inner : BindingDigest
  root : BindingDigest
  nonceAddress : deviceMessageFitsNonce (.sha message inner) nonce
  messageRead : history after message = some inner
  bindingRead : history after (bindingAddress inner tail) = some root

/-- A tested auxiliary input is already pinned in the actual pre-nonce
history. Its dependencies are actual ordinary SHA reads in the completed
checker run. The field case uses the parsed profile's native field domain. -/
inductive LoggedPrefixPin {limbs N L : Nat} (base : BbsEphRequest limbs N L) (nonce : AnnexVerifierNonce)
    (before after : List PrefixHashRead) : Prop where
  | shake (source : LoggedDeviceRoot nonce after) (word : Prefix128)
      (pinned : PrefixHashRead.shakeRootAt before source.root = some word)
  | transfer (source : LoggedDeviceRoot nonce after) (j : Fin limbs) (i : Fin base.transfer.reps)
      (d : BindingDigest) (pinned : history before (transferAddress source.root j i) = some d)
  | field (source : LoggedDeviceRoot nonce after) (tag : Fin 3) (round : SMRound)
      (seed d : BindingDigest)
      (seedRead : history after (b0Key (prefixFieldPayload tag round source.root) (deviceFieldDST tag)) = some seed)
      (pinned : history before (blockKey seed.val 1 (deviceFieldDST tag)) = some d)
  | bbs (payload : ByteArray) (seed d : BindingDigest)
      (nonceAddress : bbsB0FitsNonce base (.sha (b0Key payload bbsTag) seed) nonce)
      (seedRead : history after (b0Key payload bbsTag) = some seed)
      (pinned : PrefixHashRead.bbsFirstAt before seed = some d)

/-- All four kinds of pin share the same fresh-SHA hit event. Each direct
read uses the raw nonce-bearing verifier message or the raw BBS first block. -/
theorem loggedPrefixPin_charged {limbs N L : Nat} (base : BbsEphRequest limbs N L)
    (fits : limbs * base.transfer.reps ≤ 65536) (nonce : AnnexVerifierNonce)
    (before after : List PrefixHashRead) (pin : LoggedPrefixPin base nonce before after) :
    PrefixNonceHit deviceMessageFitsNonce before nonce ∨ PrefixNonceHit (bbsB0FitsNonce base) before nonce ∨
      NewPrefixDigest (history before) (history after) (prefixCoordinateTargets limbs base.transfer.reps before) := by
  have deviceNonce (s : LoggedDeviceRoot nonce after) :
      (∃ d, .sha s.message d ∈ before) → PrefixNonceHit deviceMessageFitsNonce before nonce := by
    rintro ⟨d, h⟩
    exact ⟨_, h, s.nonceAddress⟩
  cases pin with
  | shake s word h =>
    rcases coordinateShakePin_split limbs base.transfer.reps before (history after) s.message s.tail s.inner s.root
      word s.messageRead s.bindingRead h with direct | hit
    · exact Or.inl (deviceNonce s direct)
    · exact Or.inr (Or.inr hit)
  | transfer s j i d h =>
    rcases coordinateTransferPin_split limbs base.transfer.reps fits before (history after) s.message s.tail s.inner s.root
      d j i s.messageRead s.bindingRead h with direct | hit
    · exact Or.inl (deviceNonce s direct)
    · exact Or.inr (Or.inr hit)
  | field s tag round seed d seedRead h =>
    rcases coordinateFieldPin_split limbs base.transfer.reps before (history after) s.message s.tail s.inner s.root
      seed d tag round s.messageRead s.bindingRead seedRead h with direct | hit
    · exact Or.inl (deviceNonce s direct)
    · exact Or.inr (Or.inr hit)
  | bbs payload seed d nonceAddress seedRead h =>
    rcases coordinateBbsPin_split limbs base.transfer.reps before (history after) payload seed d seedRead h with direct | hit
    · obtain ⟨d, addressed⟩ := direct
      exact Or.inr (Or.inl ⟨_, addressed, nonceAddress⟩)
    · exact Or.inr (Or.inr hit)

variable {A B Nonce : Type} [SampleableType Nonce] {limbs N L : Nat}

/-- Charge the union of the logged pins once around an adaptive retained
original. The post cut can perform the actual full checker and arbitrary
other work within `qPost`, which counts only its mixed public reads. -/
theorem recordPrefixAndRun_auxPins_le (base : BbsEphRequest limbs N L)
    (fits : limbs * base.transfer.reps ≤ 65536)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (setup : OracleComp MixedPublicReads (Option A)) (finish : A → Nonce → OracleComp MixedPublicReads B)
    (qPrefix qPost : Nat) (prefixBound : IsQueryBoundP setup prefixHashQuery qPrefix)
    (postBound : ∀ a n, IsQueryBoundP (finish a n) prefixHashQuery qPost)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) (fun _ => none)}[
      ∃ n b, z.2.1 = some (n,b) ∧ LoggedPrefixPin base (encode n) z.2.2.1 z.2.2.2] ≤
    (qPrefix : ℝ≥0∞) * ν + ((qPrefix : ℝ≥0∞) * ν + (qPost : ℝ≥0∞) *
      (((9 * qPrefix : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞))) := by
  let run := runMixedPublic (recordPrefixAndRun setup (independentNonceSuffix finish)) (fun _ => none)
  let device := fun z : Option A × Option (Nonce × B) × List PrefixHashRead × List PrefixHashRead =>
    ∃ n b, z.2.1 = some (n,b) ∧ PrefixNonceHit (fun r n => deviceMessageFitsNonce r (encode n)) z.2.2.1 n
  let bbs := fun z : Option A × Option (Nonce × B) × List PrefixHashRead × List PrefixHashRead =>
    ∃ n b, z.2.1 = some (n,b) ∧ PrefixNonceHit (fun r n => bbsB0FitsNonce base r (encode n)) z.2.2.1 n
  let hit := fun z : Option A × Option (Nonce × B) × List PrefixHashRead × List PrefixHashRead =>
    NewPrefixDigest (history z.2.2.1) (history z.2.2.2) (prefixCoordinateTargets limbs base.transfer.reps z.2.2.1)
  refine (prEvent_mono run _ (fun z => device z ∨ bbs z ∨ hit z) (fun z pin => ?_)).trans ?_
  · obtain ⟨n, b, retained, pinned⟩ := pin
    rcases loggedPrefixPin_charged base fits (encode n) z.2.2.1 z.2.2.2 pinned with direct | direct | fresh
    · exact Or.inl ⟨n,b,retained,direct⟩
    · exact Or.inr (Or.inl ⟨n,b,retained,direct⟩)
    · exact Or.inr (Or.inr fresh)
  · refine (prEvent_or_le run _ _).trans (add_le_add ?_ ((prEvent_or_le run _ _).trans (add_le_add ?_ ?_)))
    · exact recordPrefixAndRun_nonceTargets_le setup finish qPrefix prefixBound
        (fun r n => deviceMessageFitsNonce r (encode n))
        (fun r _ _ hn hm => encodeInj (deviceMessageFitsNonce_unique r _ _ hn hm)) ν point
    · exact recordPrefixAndRun_nonceTargets_le setup finish qPrefix prefixBound
        (fun r n => bbsB0FitsNonce base r (encode n))
        (fun r _ _ hn hm => encodeInj (bbsB0FitsNonce_unique base r _ _ hn hm)) ν point
    · refine recordPrefixAndRun_digestTargets_le setup _ (prefixCoordinateTargets limbs base.transfer.reps)
        9 qPrefix qPost (prefixCoordinateTargets_card limbs base.transfer.reps) prefixBound ?_
      rintro (_ | a)
      · exact isQueryBoundP_pure _ _ _
      · rw [independentNonceSuffix, ← Nat.zero_add qPost]
        apply isQueryBoundP_bind (liftCoins_budget _)
        intro n _
        rw [isQueryBoundP_map_iff]
        simpa only [Nat.zero_add] using postBound a n

end DeviceBinding.AnonymousEnrollment
