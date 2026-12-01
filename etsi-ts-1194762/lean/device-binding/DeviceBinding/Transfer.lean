-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
module

public import Mathlib.Algebra.Module.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# Device commitment transfer (A.7.2.7.2)

The statements below model parsed group elements, integer challenges and responses, and
canonical opening scalars. The groups are additive modules over their scalar rings. Two
accepted responses give both Pedersen openings by differences in the respective scalar rings.
If the BLS value is in limb range, the verifier's integer bounds make the two values agree.
-/

@[expose] public section

namespace DeviceBinding

/-- BLS12-381 G1 order from A.5.1. -/
def blsOrder : ℕ := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

/-- Tom-256 group order, the P-256 base field prime. -/
def tomOrder : ℕ := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff

abbrev BLSScalar := ZMod blsOrder
abbrev TomScalar := ZMod tomOrder

structure TransferConfig where
  bx : ℕ
  reps : ℕ
  bc : ℕ
  bf : ℕ

def TransferConfig.lower (cfg : TransferConfig) : ℕ := 2 ^ (cfg.bx + cfg.bc)
def TransferConfig.upper (cfg : TransferConfig) : ℕ := 2 ^ (cfg.bx + cfg.bc + cfg.bf)
def TransferConfig.challengeBound (cfg : TransferConfig) : ℕ := 2 ^ cfg.bc

/-- `valid_transfer_config` from A.7.2.5. -/
structure TransferConfig.Valid (cfg : TransferConfig) : Prop where
  repsMin : 1 ≤ cfg.reps
  repsMax : cfg.reps ≤ 4
  challengeByteAligned : cfg.bc % 8 = 0
  challengeMin : 64 ≤ cfg.bc
  challengeMax : cfg.bc ≤ 128
  abortMin : 8 ≤ cfg.bf
  abortMax : cfg.bf ≤ 32
  responseBitsMax : cfg.bx + cfg.bc + cfg.bf ≤ 254
  challengeBitsTotal : 128 ≤ cfg.reps * cfg.bc

structure TransferStatement (G1 Tom : Type*) where
  D : G1
  T : Tom
  K1 : G1
  K2 : Tom

structure TransferResponse where
  c : ℕ
  z : ℕ
  s1 : BLSScalar
  s2 : TomScalar

structure TransferOpenings where
  blsMessage : BLSScalar
  blsOpening : BLSScalar
  tomMessage : TomScalar
  tomOpening : TomScalar

variable {G1 Tom : Type*} [AddCommGroup G1] [AddCommGroup Tom]
  [Module BLSScalar G1] [Module TomScalar Tom]

/-- `TransferVerify` on the parsed domain of A.7.2.7.2. In particular `c` and `z` are
nonnegative integers, as they are for decoded responses and generated challenges. -/
structure TransferVerify (cfg : TransferConfig) (Y0 Y1 : G1) (GT HT : Tom)
    (stm : TransferStatement G1 Tom) (response : TransferResponse) : Prop where
  responseLower : cfg.lower ≤ response.z
  responseUpper : response.z < cfg.upper
  challengeUpper : response.c < cfg.challengeBound
  blsCheck : (response.z : BLSScalar) • Y0 + response.s1 • Y1 =
    stm.K1 + (response.c : BLSScalar) • stm.D
  tomCheck : (response.z : TomScalar) • GT + response.s2 • HT =
    stm.K2 + (response.c : TomScalar) • stm.T

def transferOpeningQuotient {q : ℕ} (a b : ℕ) (x y : ZMod q) : ZMod q :=
  ((b : ZMod q) - (a : ZMod q))⁻¹ * (y - x)

/-- Both proposed openings are computed from the two local responses. -/
def extractTransfer (a b : TransferResponse) : TransferOpenings where
  blsMessage := transferOpeningQuotient a.c b.c (a.z : BLSScalar) (b.z : BLSScalar)
  blsOpening := transferOpeningQuotient a.c b.c a.s1 b.s1
  tomMessage := transferOpeningQuotient a.c b.c (a.z : TomScalar) (b.z : TomScalar)
  tomOpening := transferOpeningQuotient a.c b.c a.s2 b.s2

private theorem blsOrder_gt : 2 ^ 254 < blsOrder := by norm_num [blsOrder]
private theorem tomOrder_gt : blsOrder < tomOrder := by norm_num [blsOrder, tomOrder]

private theorem response_bound_bls {cfg : TransferConfig} (valid : cfg.Valid) :
    cfg.upper < blsOrder :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) valid.responseBitsMax) blsOrder_gt

private theorem challenge_bound_bls {cfg : TransferConfig} (valid : cfg.Valid) :
    cfg.challengeBound < blsOrder :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (valid.challengeMax.trans (by decide)))
    blsOrder_gt

private theorem natCast_eq_of_lt {q a b : ℕ} (ha : a < q) (hb : b < q)
    (h : (a : ZMod q) = (b : ZMod q)) : a = b := by
  simpa only [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] using congrArg ZMod.val h

/-- Different canonical integers have invertible difference modulo the prime order. -/
theorem challengeDiff_isUnit {q a b : ℕ} (prime : q.Prime)
    (ha : a < q) (hb : b < q) (hne : a ≠ b) : IsUnit ((b : ZMod q) - (a : ZMod q)) := by
  let _ : NeZero q := ⟨prime.ne_zero⟩
  have hdiff : (b : ZMod q) - (a : ZMod q) ≠ 0 := by
    intro h
    exact hne (natCast_eq_of_lt ha hb (sub_eq_zero.mp h).symm)
  rw [← ZMod.natCast_zmod_val ((b : ZMod q) - (a : ZMod q)), ZMod.isUnit_iff_coprime,
    Nat.coprime_comm, prime.coprime_iff_not_dvd]
  intro hdiv
  have hval := Nat.eq_zero_of_dvd_of_lt hdiv (ZMod.val_lt ((b : ZMod q) - (a : ZMod q)))
  apply hdiff
  rw [← ZMod.natCast_zmod_val ((b : ZMod q) - (a : ZMod q)), hval, Nat.cast_zero]

private theorem extractOpening {q a b : ℕ} {P : Type*} [AddCommGroup P] [Module (ZMod q) P]
    {g h C K : P} {za zb sa sb : ZMod q}
    (ha : za • g + sa • h = K + (a : ZMod q) • C)
    (hb : zb • g + sb • h = K + (b : ZMod q) • C)
    (hu : IsUnit ((b : ZMod q) - (a : ZMod q))) :
    C = transferOpeningQuotient a b za zb • g + transferOpeningQuotient a b sa sb • h := by
  have hdiff : (zb - za) • g + (sb - sa) • h = ((b : ZMod q) - (a : ZMod q)) • C := by
    calc
      (zb - za) • g + (sb - sa) • h = (zb • g + sb • h) - (za • g + sa • h) := by
        rw [sub_smul, sub_smul]
        abel
      _ = ((b : ZMod q) - (a : ZMod q)) • C := by
        rw [hb, ha, sub_smul]
        abel
  symm
  simp only [transferOpeningQuotient]
  rw [mul_smul, mul_smul, ← smul_add, hdiff, ← mul_smul,
    ZMod.inv_mul_of_unit _ hu, one_smul]

private theorem challengeDiff_units {cfg : TransferConfig} {Y0 Y1 : G1} {GT HT : Tom}
    {stm : TransferStatement G1 Tom} {a b : TransferResponse}
    (blsPrime : blsOrder.Prime) (tomPrime : tomOrder.Prime)
    (valid : cfg.Valid) (ha : TransferVerify cfg Y0 Y1 GT HT stm a)
    (hb : TransferVerify cfg Y0 Y1 GT HT stm b) (hne : a.c ≠ b.c) :
    IsUnit ((b.c : BLSScalar) - (a.c : BLSScalar)) ∧
      IsUnit ((b.c : TomScalar) - (a.c : TomScalar)) := by
  have haBound := ha.challengeUpper.trans (challenge_bound_bls valid)
  have hbBound := hb.challengeUpper.trans (challenge_bound_bls valid)
  exact ⟨challengeDiff_isUnit blsPrime haBound hbBound hne,
    challengeDiff_isUnit tomPrime (haBound.trans tomOrder_gt) (hbBound.trans tomOrder_gt) hne⟩

/-- Two accepting responses for the same statement and announcements give both openings. -/
theorem transferExtract {cfg : TransferConfig} {Y0 Y1 : G1} {GT HT : Tom}
    {stm : TransferStatement G1 Tom} {a b : TransferResponse}
    (blsPrime : blsOrder.Prime) (tomPrime : tomOrder.Prime) (valid : cfg.Valid)
    (ha : TransferVerify cfg Y0 Y1 GT HT stm a) (hb : TransferVerify cfg Y0 Y1 GT HT stm b)
    (hne : a.c ≠ b.c) :
    stm.D = (extractTransfer a b).blsMessage • Y0 + (extractTransfer a b).blsOpening • Y1 ∧
    stm.T = (extractTransfer a b).tomMessage • GT + (extractTransfer a b).tomOpening • HT := by
  obtain ⟨hBLS, hTom⟩ := challengeDiff_units blsPrime tomPrime valid ha hb hne
  exact ⟨extractOpening ha.blsCheck hb.blsCheck hBLS, extractOpening ha.tomCheck hb.tomCheck hTom⟩

private theorem challengeMul_le_response {cfg : TransferConfig} {Y0 Y1 : G1} {GT HT : Tom}
    {stm : TransferStatement G1 Tom} {a : TransferResponse} {m : ℕ}
    (ha : TransferVerify cfg Y0 Y1 GT HT stm a) (hm : m < 2 ^ cfg.bx) : a.c * m ≤ a.z := by
  apply le_trans _ ha.responseLower
  exact le_of_lt (by
    simpa only [TransferConfig.lower, TransferConfig.challengeBound, pow_add, mul_comm] using
      Nat.mul_lt_mul_of_lt_of_lt ha.challengeUpper hm)

private theorem natOffset_cast (q z c m : ℕ) (h : c * m ≤ z) :
    ((z - c * m : ℕ) : ZMod q) = (z : ZMod q) - (c : ZMod q) * (m : ZMod q) := by
  rw [Nat.cast_sub h, Nat.cast_mul]

private theorem quotient_eq_of_offset_eq {q a b : ℕ} {za zb m : ZMod q}
    (hu : IsUnit ((b : ZMod q) - (a : ZMod q))) :
    transferOpeningQuotient a b za zb = m ↔ zb - (b : ZMod q) * m = za - (a : ZMod q) * m := by
  constructor
  · intro hm
    have h := congrArg (fun x => ((b : ZMod q) - (a : ZMod q)) * x) hm
    simp only [transferOpeningQuotient, ← mul_assoc, ZMod.mul_inv_of_unit _ hu, one_mul] at h
    linear_combination h
  · intro h
    have hprod : zb - za = ((b : ZMod q) - (a : ZMod q)) * m := by linear_combination h
    rw [transferOpeningQuotient, hprod, ← mul_assoc, ZMod.inv_mul_of_unit _ hu, one_mul]

/-- Under the limb bound, the extracted Tom-256 value is the cast of the canonical BLS scalar.
Each accepted response fixes a nonnegative offset `z - c * m` below the BLS order. The BLS
quotient makes these offsets equal modulo the order, so they are equal as natural numbers. -/
theorem transferExtract_value_eq {cfg : TransferConfig} {Y0 Y1 : G1} {GT HT : Tom}
    {stm : TransferStatement G1 Tom} {a b : TransferResponse}
    (blsPrime : blsOrder.Prime) (tomPrime : tomOrder.Prime) (valid : cfg.Valid)
    (ha : TransferVerify cfg Y0 Y1 GT HT stm a) (hb : TransferVerify cfg Y0 Y1 GT HT stm b)
    (hne : a.c ≠ b.c) (limbBound : (extractTransfer a b).blsMessage.val < 2 ^ cfg.bx) :
    (extractTransfer a b).tomMessage = ((extractTransfer a b).blsMessage.val : TomScalar) := by
  let m := (extractTransfer a b).blsMessage.val
  have haMul := challengeMul_le_response ha limbBound
  have hbMul := challengeMul_le_response hb limbBound
  obtain ⟨hBLS, hTom⟩ := challengeDiff_units blsPrime tomPrime valid ha hb hne
  let _ : NeZero blsOrder := ⟨blsPrime.ne_zero⟩
  have hbase : (m : BLSScalar) = (extractTransfer a b).blsMessage := ZMod.natCast_zmod_val _
  have hBLSOffset : (b.z : BLSScalar) - (b.c : BLSScalar) * (m : BLSScalar) =
      (a.z : BLSScalar) - (a.c : BLSScalar) * (m : BLSScalar) := by
    apply (quotient_eq_of_offset_eq hBLS).mp
    exact hbase.symm
  have hOffset : b.z - b.c * m = a.z - a.c * m := by
    apply natCast_eq_of_lt ((Nat.sub_le ..).trans_lt (hb.responseUpper.trans (response_bound_bls valid)))
      ((Nat.sub_le ..).trans_lt (ha.responseUpper.trans (response_bound_bls valid)))
    simpa only [natOffset_cast blsOrder a.z a.c m haMul, natOffset_cast blsOrder b.z b.c m hbMul]
      using hBLSOffset
  apply (quotient_eq_of_offset_eq hTom).mpr
  simpa only [natOffset_cast tomOrder a.z a.c m haMul, natOffset_cast tomOrder b.z b.c m hbMul]
    using congrArg (fun offset : ℕ => (offset : TomScalar)) hOffset

/-- Both commitments open to the same in-range integer after extracting the two responses. -/
theorem transferExtract_sameLimb {cfg : TransferConfig} {Y0 Y1 : G1} {GT HT : Tom}
    {stm : TransferStatement G1 Tom} {a b : TransferResponse}
    (blsPrime : blsOrder.Prime) (tomPrime : tomOrder.Prime) (valid : cfg.Valid)
    (ha : TransferVerify cfg Y0 Y1 GT HT stm a) (hb : TransferVerify cfg Y0 Y1 GT HT stm b)
    (hne : a.c ≠ b.c) (limbBound : (extractTransfer a b).blsMessage.val < 2 ^ cfg.bx) :
    stm.D = (extractTransfer a b).blsMessage • Y0 + (extractTransfer a b).blsOpening • Y1 ∧
    stm.T = ((extractTransfer a b).blsMessage.val : TomScalar) • GT +
      (extractTransfer a b).tomOpening • HT := by
  obtain ⟨hBLS, hTom⟩ := transferExtract blsPrime tomPrime valid ha hb hne
  rw [transferExtract_value_eq blsPrime tomPrime valid ha hb hne limbBound] at hTom
  exact ⟨hBLS, hTom⟩

end DeviceBinding
