-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SourceEphAttachment
import DeviceBinding.SharedShaShakeProjection
import DeviceBinding.PublicXmdWireEncoding

namespace DeviceBinding.AcceptedTranscript

open SharedShaReplay SharedShaXmd

/-- The selected challenge rows read over the public source's octet keys.
The SHAKE function interprets each 16-octet reply as a little-endian word. -/
def SourceEphChallengeRows.ofPublicTables (sha : Octets → BindingDigest) (shake : Octets → Prefix128)
    (profile : Profile) (limbs reps bits : Nat) (root : BindingDigest) : SourceEphChallengeRows limbs reps :=
  let field := fun text dst => sourceFixedExpand sha (octets text) (octets dst) % coordinatePrime
  let bit := fun i : SMRound => (shake (octets (ShakeProjection.address root))).val / 2 ^ i.val % 2
  { transfer := fun index =>
      let text := frame (deviceDST "transfer-challenge") (digestFields root ++ [("i", be 2 index.val)])
      (sha (octets text)).val / 2 ^ (256 - bits)
    curve := field (frame (deviceDST "on-curve-challenge") (digestFields root)) (deviceFieldDST 0)
    link := field (frame (deviceDST "link-challenge") (digestFields root)) (deviceFieldDST 1)
    smBit := bit
    smPA := match profile with
      | .sharedBit => bit
      | .separatePA => fun i => field
          (frame (deviceDST "pa-challenge") (digestFields root ++ [("round", be 2 i.val)])) (deviceFieldDST 2) }

private theorem smBit_toNat (word : Prefix128) (i : SMRound) :
    (ShakeProjection.bitsEquiv word i).toNat = word.val / 2 ^ i.val % 2 := by
  rw [ShakeProjection.bitsEquiv_bit]
  let x := word.val / 2 ^ i.val % 2
  change (decide (x = 1)).toNat = x
  have range : x < 2 := Nat.mod_lt _ (by decide)
  by_cases one : x = 1
  · simp [one]
  · have zero : x = 0 := by omega
    simp [zero]

/-- The concrete observation projects to the source rows on the same
registered primitive addresses in both A.7.2 profiles. -/
theorem SourceEphChallengeRows.ofObserved_publicTables (sha : Octets → BindingDigest)
    (shake : Octets → Prefix128) (profile : Profile) (limbs reps bits : Nat)
    (width : bits ≤ 256) (root : BindingDigest) :
    SourceEphChallengeRows.ofObserved
      (projectDeviceTuple profile limbs reps bits (width.trans (by decide))
        (root, fixedVerifierWords (fun key => sha (octets key)) (fun key => shake (octets key))
          profile limbs reps root)).2 =
      SourceEphChallengeRows.ofPublicTables sha shake profile limbs reps bits root := by
  let hash := fun key : ByteArray => sha (octets key)
  let rng := fun key : ByteArray => shake (octets key)
  let words := (projectDeviceTuple profile limbs reps bits (width.trans (by decide))
    (root, fixedVerifierWords hash rng profile limbs reps root)).2
  have transfers : ∀ index : Fin (limbs * reps),
      (SourceEphChallengeRows.ofObserved words).transfer index =
        (SourceEphChallengeRows.ofPublicTables sha shake profile limbs reps bits root).transfer index := by
    intro index
    let ji := finProdFinEquiv.symm index
    have order : transferDerivationIndex ji.1 ji.2 = index := finProdFinEquiv.apply_symm_apply index
    change ((splitRawWord bits (by omega)
      (prefixWord (by decide : 256 ≤ 384) (sha (octets (transferAddress root ji.1 ji.2))))).1).val = _
    rw [transferPrefix_value bits width,transferAddress,order]
    rfl
  have curve : (SourceEphChallengeRows.ofObserved words).curve =
      (SourceEphChallengeRows.ofPublicTables sha shake profile limbs reps bits root).curve := by
    change (toFieldWord (fixedExpand hash (frame (deviceDST "on-curve-challenge") (digestFields root))
      (deviceFieldDST 0))).val % coordinatePrime = _
    rw [fixedExpand_sourceWords]
    rfl
  have link : (SourceEphChallengeRows.ofObserved words).link =
      (SourceEphChallengeRows.ofPublicTables sha shake profile limbs reps bits root).link := by
    change (toFieldWord (fixedExpand hash (frame (deviceDST "link-challenge") (digestFields root))
      (deviceFieldDST 1))).val % coordinatePrime = _
    rw [fixedExpand_sourceWords]
    rfl
  have bitsEq : ∀ i, (words.smBit i).toNat =
      (shake (octets (ShakeProjection.address root))).val / 2 ^ i.val % 2 := by
    intro i
    dsimp only [words]
    rw [ShakeProjection.projectVerifier_smBit]
    exact smBit_toNat _ i
  have pa : ∀ i, (SourceEphChallengeRows.ofObserved words).smPA i =
       (SourceEphChallengeRows.ofPublicTables sha shake profile limbs reps bits root).smPA i := by
    intro i
    cases profile with
    | sharedBit =>
      cases h : words.smBit i <;> simpa [SourceEphChallengeRows.ofObserved,SourceEphChallengeRows.ofPublicTables,
        paChallenge,h] using bitsEq i
    | separatePA =>
      change (toFieldWord (fixedExpand hash
        (frame (deviceDST "pa-challenge") (digestFields root ++ [("round", be 2 i.val)]))
        (deviceFieldDST 2))).val % coordinatePrime = _
      rw [fixedExpand_sourceWords]
      rfl
  change SourceEphChallengeRows.ofObserved words = _
  cases left : SourceEphChallengeRows.ofObserved words with
  | mk lt lc ll lb lp =>
    cases right : SourceEphChallengeRows.ofPublicTables sha shake profile limbs reps bits root with
    | mk rt rc rl rb rp =>
      have sm := funext bitsEq
      change (SourceEphChallengeRows.ofObserved words).smBit =
        (SourceEphChallengeRows.ofPublicTables sha shake profile limbs reps bits root).smBit at sm
      rw [left,right] at transfers curve link sm pa
      simp only [SourceEphChallengeRows.mk.injEq]
      exact ⟨funext transfers,curve,link,sm,funext pa⟩

/-- The byte-indexed native observer, with its source reply functions
obtained by serializing the same octet keys. -/
theorem SourceEphChallengeRows.ofObserved_publicByteTables (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (profile : Profile) (limbs reps bits : Nat)
    (width : bits ≤ 256) (root : BindingDigest) :
    SourceEphChallengeRows.ofObserved (projectDeviceTuple profile limbs reps bits (width.trans (by decide))
        (root, fixedVerifierWords sha shake profile limbs reps root)).2 =
      SourceEphChallengeRows.ofPublicTables (fun key => sha (bytes key)) (fun key => shake (bytes key))
        profile limbs reps bits root := by
  simpa only [bytes_octets] using
    SourceEphChallengeRows.ofObserved_publicTables (fun key => sha (bytes key)) (fun key => shake (bytes key))
      profile limbs reps bits width root

end DeviceBinding.AcceptedTranscript
