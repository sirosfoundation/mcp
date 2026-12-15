-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPersistent

/-! # Pay for each previously occupied address at most once -/

namespace DeviceBinding.PSFour.Typed.Six.Persistent

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open CanonicalFourSlot
open OracleComp OracleSpec ENNReal Session MeasureTheory OracleObservation

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ) {State : Type}

local notation "H" => PSFour.Address GT 6 6 0
local notation "Table" => Cache H (Reply 4)
local notation "Y" => Option (ReadPacket p)
local notation "R" => PluginNonce × Bool
local notation "P" => PS.publicKey p.base k
local notation "holder" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig (scalar p)) base (rawMessages d) k v

open SharedBitWirePrivacy G2
local notation "real" => held p d e holder
local notation "ideal" => sample p e base P

private def pointOf : H → Option P256Point :=
  Sum.elim (fun _ => none) (mixedEncoder registeredDevicePointEncoding).point

omit [DecidableEq (PSFour.Address GT 6 6 0)] [AddCommGroup GT] [Module BLSScalar GT] in
private theorem scalar_none (x : PSDatePm.Address GT 6 6 0) :
    pointOf (Setup.translate x) = none := by
  rcases x with _ | ⟨i,u⟩
  · rfl
  change (mixedEncoder registeredDevicePointEncoding).point (scalarKey i.succ u) = _
  unfold scalarKey
  split <;> rfl

omit [DecidableEq (PSFour.Address GT 6 6 0)] [AddCommGroup GT] [Module BLSScalar GT] in
private theorem partition (l : List H) :
    (l.filter (fun x => (pointOf x).isNone)).length +
      (l.filterMap pointOf).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : pointOf a <;> simp [h] <;> omega

/-- Fixed device simulation term plus the capped signing-point
comparison. Empty effective prior covers avoid the latter term. -/
noncomputable def fixedFee : ℝ≥0∞ :=
  deviceLoss + 128 * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞))

noncomputable def fee (m : ℕ) : ℝ≥0∞ :=
  fixedFee + m * (blsOrder : ℝ≥0∞)⁻¹

theorem single_price (j : ℕ) (ks : List P256Point) (m : ℕ) (h : j + ks.length ≤ m) :
    (j : ℝ≥0∞) / blsOrder + deviceContact ks + deviceLoss ≤ fee m := by
  have cmp : (blsOrder : ℝ≥0∞) ≤ ((p256Order - 5 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by decide : blsOrder ≤ p256Order - 5)
  have byPoints : deviceContact ks ≤
      ks.length / (blsOrder : ℝ≥0∞) + 128 * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞)) := by
    unfold deviceContact
    split
    · exact zero_le
    · exact add_le_add (ENNReal.div_le_div_left cmp _) le_rfl
  refine (add_le_add (add_le_add le_rfl byPoints) le_rfl).trans ?_
  have h' : (j : ℝ≥0∞) + ks.length ≤ m := by exact_mod_cast h
  refine le_trans ?_ (add_le_add (le_refl fixedFee)
    (mul_le_mul' h' (le_refl (blsOrder : ℝ≥0∞)⁻¹)))
  simp only [fixedFee,div_eq_mul_inv]
  exact le_of_eq (by ring)

variable (start : Cache (PSFour.Address GT 6 6 0) (Reply 4))
    (m : ℕ) (size : CacheSize start m)

include gen size in
theorem single (i : PluginNonce × Bool) :
    tv (real i start) (ideal i start) ≤ fee m := by
  obtain ⟨l,len,covered⟩ := size
  let ks := l.filterMap pointOf
  let sc := l.filter (fun x => (pointOf x).isNone)
  have left : ScalarCover p i.1 start sc.toFinset := by
    intro x _ _ seen
    exact List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨covered _ seen,by rw [scalar_none]; rfl⟩)
  have right : PointCover start ks := fun f h =>
    List.mem_filterMap.mpr ⟨_,covered _ h,(mixedEncoder registeredDevicePointEncoding).pointReads f⟩
  refine (one_after p d i.1 e base start i.2 k v gen _ _ left right).trans
    (single_price _ _ _ ?_)
  exact (Nat.add_le_add_right (List.toFinset_card_le sc) ks.length).trans
    ((partition l).trans_le len)

variable (rs : List (Observer p GT State)) (s : State)

include gen size in
theorem schedule_price :
    tv (Session.run real (rs.map Round.step) s start)
      (Session.run ideal (rs.map Round.step) s start) ≤ schedule fee 36 rs m := by
  let : MeasurableSpace (Transcript p GT State) := ⊤
  rw [tv,measureETVDist_comm]
  refine oracle_bound ideal real (fun _ => True) fee 36 ?_ ?_ rs s start m size
    (all_choices p rs s start _)
  · intro i _ c n hn
    let : MeasurableSpace (WalletResult p GT) := ⊤
    rw [tv,measureETVDist_comm]
    exact single p d e base gen k v c n hn i
  · intro i _ c n hn z hz
    exact (heldAfter_extends p d i.1 e base c i.2 k v hz).2 n hn

noncomputable def budget (r m q : ℕ) : ℝ≥0∞ :=
  r * fixedFee + ((r * (m + q) + (36 + q) * r.choose 2 : ℕ) : ℝ≥0∞) / blsOrder

include gen size in
theorem adaptive_wallet (q : ℕ) (limit : ∀ a ∈ rs, a.queries ≤ q) :
    tv (Session.run real (rs.map Round.step) s start)
      (Session.run ideal (rs.map Round.step) s start) ≤ budget rs.length m q := by
  refine (schedule_price p d e base gen k v start m size rs s).trans ?_
  unfold budget
  rw [div_eq_mul_inv]
  exact affine_schedule fixedFee (blsOrder : ℝ≥0∞)⁻¹ 36 rs m q limit

include gen size in
theorem adaptive_two (d' : {s : P256Scalar // s ≠ 0}) (v' : BLSScalarˣ)
    (q : ℕ) (limit : ∀ a ∈ rs, a.queries ≤ q) :
    let w := (scalar p).toConfig.issuedHolder base (rawMessages d') k v'
    tv (Session.run real (rs.map Round.step) s start)
      (Session.run (held p d' e w) (rs.map Round.step) s start) ≤
        2 * budget rs.length m q := by
  let : MeasurableSpace (Transcript p GT State) := ⊤
  rw [two_mul]
  exact (measureETVDist_triangle _ (Session.run ideal (rs.map Round.step) s start) _).trans
    (add_le_add (adaptive_wallet p d e base gen k v start m size rs s q limit)
      ((measureETVDist_comm _ _).trans_le
        (adaptive_wallet p d' e base gen k v' start m size rs s q limit)))

end DeviceBinding.PSFour.Typed.Six.Persistent
