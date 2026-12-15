-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPriorContact
import DeviceBinding.PSFourOwnDeviceLoss

/-! # Full six-coordinate PS presentation after prior mixed logical reads -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
open PriorReplay
variable (old : Cache (PSFour.Address GT 6 6 0) (Reply 4))

open Socket.Credential.Session MeasureTheory OracleObservation

variable (direct : Bool)
    (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ)
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (prior : Finset (PSFour.Address GT 6 6 0)) (known : List P256Point)
    (scalars : ScalarCover p n old prior) (points : PointCover old known)

local notation "C₃" => scalar p
local notation "holder" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig (scalar p)) base (rawMessages d) k v
local notation "wallet" => phase p d n e holder direct

/-- The issued holder runs the original wallet, starting at an arbitrary
prior table. No verifier query is made on an abort. -/
noncomputable def heldAfter : ProbComp (WalletResult p GT) :=
  (simulateQ roImpl wallet).run old

/-- The public simulation restores old answers, keeping every attempted
new cell. Conflicts give an extra stop only in the comparison program. -/
noncomputable def publicAfter (key : PS.Public BlsG2 6) : ProbComp (WalletResult p GT) :=
  protect old <$> simulateCache p e base direct key n

theorem heldAfter_extends {z : WalletResult p GT}
    (hz : z ∈ support (heldAfter p d n e base old direct k v)) :
    Extends z.2 old ∧ ∀ m, CacheSize old m → CacheSize z.2 (m + 36) := by
  refine ⟨(supported_fixed wallet old z.2 z.1 hz).1,fun m h => ?_⟩
  exact roImpl_size wallet 36 m old
    ((isQueryBoundP_congr_pred fun i => by cases i <;> rfl).mp
      (phase_calls p d n e holder direct)) h z hz

theorem publicAfter_extends (key : PS.Public BlsG2 6) {z : WalletResult p GT}
    (hz : z ∈ support (publicAfter p n e base old direct key)) :
    Extends z.2 old := by
  rw [publicAfter,support_map] at hz
  obtain ⟨x,_,rfl⟩ := hz
  exact (protect_extends old x).elim And.left And.left

include gen scalars points in
/-- Pointwise in the previous table and the issuer draw. No salt-fibre
bound, prior-answer independence, or conditioning on release is used. -/
theorem one_after :
    tv (heldAfter p d n e base old direct k v)
      (publicAfter p n e base old direct (PS.publicKey p.base k)) ≤
    (prior.card : ℝ≥0∞) / blsOrder + deviceContact known + deviceLoss := by
  let : MeasurableSpace (WalletResult p GT) := ⊤
  have fresh : tv ((simulateQ roImpl wallet).run (fun _ => none))
      (simulateCache p e base direct (PS.publicKey p.base k) n) ≤ deviceLoss := by
    refine (measureETVDist_congr EvalDistEq.rfl
      (scalar_cache_step p d n e base direct gen k v).symm).trans_le ?_
    exact phase_privacy p d n e holder rfl direct
  exact (PriorReplay.charge old wallet _ fresh).trans (add_le_add
    (phase_contact p d n e old holder rfl direct prior known scalars points) le_rfl)

include gen scalars points in
theorem two_after (d' : {s : P256Scalar // s ≠ 0}) (v' : BLSScalarˣ) :
    tv (heldAfter p d n e base old direct k v)
      (heldAfter p d' n e base old direct k v') ≤
    2 * ((prior.card : ℝ≥0∞) / blsOrder + deviceContact known + deviceLoss) := by
  let : MeasurableSpace (WalletResult p GT) := ⊤
  rw [two_mul]
  exact (measureETVDist_triangle _ (publicAfter p n e base old direct (PS.publicKey p.base k)) _).trans
    (add_le_add (one_after p d n e base old direct k v gen prior known scalars points)
      ((measureETVDist_comm _ _).trans_le
        (one_after p d' n e base old direct k v' gen prior known scalars points)))

/-- An empty effective cover gives an exact equality on the entire
unfiltered result, without the fresh simulator's own error. -/
theorem disjoint_after (sc : ScalarCover p n old ∅) (dc : PointCover old []) :
    heldAfter p d n e base old direct k v =ᵈ
      merge old <$> heldAfter p d n e base (fun _ => none) direct k v := by
  apply eq_of_zero
  refine (distance old wallet (merge old) (fun _ _ => rfl)).trans ?_
  have h := phase_contact p d n e old holder rfl direct ∅ [] sc dc
  refine (prEvent_mono _ _ _ ?_).trans (h.trans (by simp [deviceContact]))
  rintro z ⟨a,u,b,ha,hb,_⟩
  exact ⟨a,by rw [ha]; rfl,by rw [hb]; rfl⟩

/-- A coarse budget needing only the total number of occupied cells.
The two disjoint domains can also be priced separately via one_after. -/
noncomputable def priorBudget (m : ℕ) : ℝ≥0∞ :=
  (m : ℝ≥0∞) / blsOrder +
    (m / ((p256Order - 5 : Nat) : ℝ≥0∞) + 128 * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞))) +
    deviceLoss

include gen in
theorem finite_after (m : ℕ) (size : CacheSize old m) :
    tv (heldAfter p d n e base old direct k v)
      (publicAfter p n e base old direct (PS.publicKey p.base k)) ≤ priorBudget m := by
  obtain ⟨l,len,covered⟩ := size
  let read : H → Option P256Point :=
    Sum.elim (fun _ => none) (mixedEncoder registeredDevicePointEncoding).point
  let ks := l.filterMap read
  have sc : ScalarCover p n old l.toFinset :=
    fun _ _ _ seen => List.mem_toFinset.mpr (covered _ seen)
  have dc : PointCover old ks := fun f h =>
    List.mem_filterMap.mpr ⟨_,covered _ h,(mixedEncoder registeredDevicePointEncoding).pointReads f⟩
  refine (one_after p d n e base old direct k v gen _ _ sc dc).trans
    (add_le_add (add_le_add ?_ ?_) le_rfl)
  · exact ENNReal.div_le_div_right (by exact_mod_cast (List.toFinset_card_le l).trans len) _
  · unfold deviceContact
    split
    · exact zero_le
    · have h : ks.length ≤ m := (List.length_filterMap_le read l).trans len
      exact add_le_add (ENNReal.div_le_div_right (by exact_mod_cast h) _) le_rfl

end DeviceBinding.PSFour.Typed.Six
