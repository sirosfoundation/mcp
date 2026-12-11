-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPublishedFixture

namespace DeviceBinding.AnonymousEnrollment.PublishedFixture

open SharedShaXmd SharedShaReplay.AuxiliaryCommon
set_option exponentiation.threshold 1024

/-! Public SHA reply rows for the two BBS expansions in the archived
`001_device_binding_shared_bit.json` presentation. These rows exclude the
issuer's CoreSign queries and all undisclosed-message mapper queries. -/

/-- The three recorded digest replies and the seed appearing at the second
block's actual byte address. -/
structure PublicXmdRows where
  initial : BindingDigest
  firstBlock : BindingDigest
  secondBlock : BindingDigest
  secondSeed : Nat
  seed_eq : initial.val ^^^ firstBlock.val = secondSeed

/-- Tie the recorded replies to the exact payload supplied by the registered
reader. Only these three cells of the ambient ordinary SHA table matter. -/
def PublicXmdRows.agrees (rows : PublicXmdRows) (sha : ByteArray → BindingDigest)
    (payload dst : ByteArray) : Prop :=
  sha (b0Key payload dst) = rows.initial ∧
  sha (blockKey rows.initial.val 1 dst) = rows.firstBlock ∧
  sha (blockKey rows.secondSeed 2 dst) = rows.secondBlock

theorem PublicXmdRows.fixedExpand_eq (rows : PublicXmdRows) {sha : ByteArray → BindingDigest}
    {payload dst : ByteArray} (agree : rows.agrees sha payload dst) :
    fixedExpand sha payload dst = output rows.firstBlock rows.secondBlock := by
  obtain ⟨initial,firstBlock,secondBlock⟩ := agree
  rw [fixedExpand, initial, firstBlock, rows.seed_eq, secondBlock]

def archivedDomainRows : PublicXmdRows where
  initial := ⟨0xb7807c3c38bccd89779a60df5b984b436cbc4dc4e47753c31e6fd9bd9a114a86, by decide⟩
  firstBlock := ⟨0x9d8b933ae4b9e990d32de68742503e5b647dc75bf440524b3ed77878fe1cde68, by decide⟩
  secondBlock := ⟨0xb1ac34f40aac49cbb72ca7d226d3284def40f336845526d4b8b40eb3d463381a, by decide⟩
  secondSeed := 0x2a0bef06dc052419a4b7865819c8751808c18a9f1037018820b8a1c5640d94ee
  seed_eq := by decide

def archivedChallengeRows : PublicXmdRows where
  initial := ⟨0x29473c40211b02116dfe6a5a43ad580e89204b0ac36874897e9738bbf2ef64f7, by decide⟩
  firstBlock := ⟨0x02a9c68280ebac8363e95bf9403f262c8d9def2decd2ee1dd196d39206c5b5ad, by decide⟩
  secondBlock := ⟨0xa62447369a2a534d17c896b30ef05bc79a9dda18aa23d889fb9e83ec38c43386, by decide⟩
  secondSeed := 0x2beefac2a1f0ae920e1731a303927e2204bda4272fba9a94af01eb29f42ad15a
  seed_eq := by decide

def archivedDomain : Nat := 0x20c9fb21089bce1daa9d8fa43706b79b107044a8b0f89d64751bc9bd03428abe

def archivedBbsChallenge : Nat := 0x65e16ce4d890a3e0eef479d2724c037bc6f1bb197f324ad6347036b30e3df542

/-- The archived issuer-domain replies reduce to the original BBS domain
through the registered 48-byte XMD-to-scalar projection. -/
theorem archivedDomain_projection {sha : ByteArray → BindingDigest} {payload : ByteArray}
    (agree : archivedDomainRows.agrees sha payload issuerDomainTag) :
    bbsScalarView (toFieldWord (fixedExpand sha payload issuerDomainTag)) = archivedDomain := by
  rw [archivedDomainRows.fixedExpand_eq agree]
  decide

/-- The archived proof replies reduce to the original saved challenge through
the same BBS scalar interface used by the registered verifier. -/
theorem archivedBbsChallenge_projection {sha : ByteArray → BindingDigest} {payload : ByteArray}
    (agree : archivedChallengeRows.agrees sha payload bbsTag) :
    bbsScalarView (toFieldWord (fixedExpand sha payload bbsTag)) = archivedBbsChallenge := by
  rw [archivedChallengeRows.fixedExpand_eq agree]
  decide

open SharedShaReplay AcceptedTranscript

/-- Apply the exact archived scalar certificates at the selected BBS
statement and proof. This leaves the native EPH projections on the same
fixed SHA and SHAKE tables. -/
theorem archivedBbsRows_publicInputs {limbs N L : Nat} {base : BbsEphRequest limbs N L}
    (profile : Profile) (bits : base.transfer.bc ≤ 384) (output : BbsEphOutput base)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (domain : let credential := output.retained.selected.credential
      archivedDomainRows.agrees sha
        (bytes (bbsDomainPayload credential.issuerPk credential.header base.generators)) issuerDomainTag)
    (challenge : archivedChallengeRows.agrees sha (bytes output.bbs.challengePayload) bbsTag) :
    let device := output.retained.retained.2
    evalVerifierReads sha shake (singleDevicePublicInputs profile bits output) =
      some (archivedDomain, archivedBbsChallenge, sha device.statement.val,
        fixedDeviceAnswer sha shake profile limbs base.transfer.reps base.transfer.bc bits
          (device.statement.val, device.wire.first.val)) := by
  intro device
  rw [singleDevicePublicInputs_eval]
  change some (bbsScalarView (toFieldWord (fixedExpand sha _ issuerDomainTag)),
    bbsScalarView (toFieldWord (fixedExpand sha _ bbsTag)), _, _) = _
  rw [archivedDomain_projection domain, archivedBbsChallenge_projection challenge]

end DeviceBinding.AnonymousEnrollment.PublishedFixture
