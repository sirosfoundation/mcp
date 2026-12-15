-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourTypedWitness
import DeviceBinding.PSFourTypedTail
import DeviceBinding.PSDatePmOriginal
import DeviceBinding.FourWalletIssuance
import DeviceBinding.FourWalletSchema

/-! # A PS-only six-coordinate fixture

The date, pseudonym and device use 0, 1, and 2 through 5 respectively.
There is no BBS issuer, key, domain, signature or registered BBS envelope
in the parameters. The schema and the issuer's limb policy are reused.
An application using this fixture still supplies its public primitives. -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

def request : FixedDeviceRequest 4 6 :=
  ⟨2,"device_key".toUTF8,bytes deviceParams,ByteArray.empty,limb⟩

def domain := octets "PS typed six/1".toUTF8 ++ encodedSchema

structure Provision where
  pg : PedGens BlsG1
  cyclic : Function.Bijective (fun z : BLSScalar => z • pg.Y1)
  base : BlsG2
  nonzero : base ≠ 0
  pm : PolynomialPseudonymPortConfig 6 1
  position : pm.positions 0 = 1
  scope : pm.scopePoint ≠ 0
  diff : pm.scopePoint ≠ pm.basePoint
  digest : ByteArray → BindingDigest

variable (p : Provision)

def scalar : PSDatePm.Config 6 6 0 1 RawIssuerMessage where
  pg := p.pg
  base := p.base
  context := domain
  pos := id
  unique := by decide
  rev := Fin.elim0
  distinct := by simp
  disjoint := by simp
  date := date
  encode := policy.encode
  admits := policy.admits
  pm := p.pm
  uniqueSeeds := by rw [List.ofFn_succ]; simp
  seedRule M h j := by
    have e : j = 0 := Subsingleton.elim _ _
    rw [e,p.position]
    intro bad
    exact (ne_of_gt h.2.2.1) (congrArg ZMod.val bad |>.trans ZMod.val_zero)

noncomputable def registered : Setup 6 6 0 1 4 RawIssuerMessage TomPoint cfg where
  C := scalar p
  codec := installed request domain
  distinct := by change (List.ofFn limb).Nodup; decide
  admitted M h := by
    obtain ⟨Q,hQ,eq⟩ := h.2.2.2
    exact (congrArg (IsDeviceEncoding 128) eq).mpr (canonicalDeviceEnrollment 128 (Or.inr (Or.inr rfl)) Q hQ).issued
  order := p256_order_annihilates
  messageHash := deviceSignatureRepresentative ∘ p.digest
  G := tomGT
  H := tomHT
  digest := p.digest
  readNonce := nonceAt request domain

theorem installed_eq : configure domain (registered p) = registered p := rfl

theorem fits : Fits request domain := by
  constructor <;> decide

variable (d : {s : P256Scalar // s ≠ 0})

theorem nym :
    (scalar p).polynomial (policy.encode ∘ rawMessages d) = p.pm.scopePoint := by
  rw [show policy.encode ∘ rawMessages d = messages d from raw_encode d]
  change Pseudonym.polynomialValue p.pm.scopeScalar
    (fun j => messages d (p.pm.positions j)) • p.pm.scopePoint = _
  simp [Pseudonym.polynomialValue,p.position,messages_seed]

theorem ready : (registered p).C.Ready (rawMessages d) := by
  have bp : p.pm.basePoint ≠ 0 := fun h =>
    (readBlsG1_checked p.pm.basePointRead).2.1 rfl (congrArg Subtype.val h)
  refine ⟨raw_admitted d,Nat.zero_le _,?_,le_rfl,p.scope,bp,?_,?_⟩
  · change (policy.encode (rawMessages d 0)).val ≤ 40176
    rw [show policy.encode (rawMessages d 0) = messages d 0 from congrFun (raw_encode d) 0,
      messages_date]
    decide
  · exact (nym p d).symm ▸ p.scope
  · exact (nym p d).symm ▸ p.diff

end DeviceBinding.PSFour.Typed.Six
