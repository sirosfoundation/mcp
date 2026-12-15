-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPriorReplay
import DeviceBinding.PSFourOwnCachePrivacy

/-! # The prior-device cost of the live PS wallet, including unsuccessful attempts -/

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

local notation "enc" => mixedEncoder registeredDevicePointEncoding
local notation "width" => count (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "project" => fun a : Reply (C).stmt.commitments.length => Prod.snd (Prod.snd a)
noncomputable def deviceTable (z : Attempt p d n r) : Cache H A :=
  carry (widen (cfg := cfg) width z.cache)

/-- The cover counts signing points, not scalar cells or transfer sets.
A cover by all decoded old nonces always suffices for a finite table. -/
def PointCover (known : List P256Point) : Prop :=
  ∀ f, (old (.inr ((enc).address f))).isSome → f.K ∈ known

noncomputable def deviceContact (known : List P256Point) : ℝ≥0∞ :=
  if known.length = 0 then 0 else
    known.length / ((p256Order - 5 : Nat) : ℝ≥0∞) + 128 * (8 / ((p256Order - 5 : Nat) : ℝ≥0∞))

variable (known : List P256Point) (cover : PointCover old known)

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem cover_points (cells : List LogicalDeviceKey)
    (bound : ∀ a, (old (.inr (.inr a))).isSome → a ∈ cells) :
    PointCover old (cells.filterMap (logicalEncoder registeredDevicePointEncoding).point) :=
  fun f h => List.mem_filterMap.mpr ⟨_,bound _ h,(logicalEncoder registeredDevicePointEncoding).pointReads f⟩

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
private theorem fresh_device_cell (z : Attempt p d n r)
    (hit : Touches old (deviceTable p d n r z)) :
    ∃ k, (old (.inr k)).isSome ∧ (z.cache k).isSome := by
  obtain ⟨a,prior,draw⟩ := hit
  cases a with
  | inl x => cases draw
  | inr k =>
    refine ⟨k,prior,?_⟩
    change ((widen (cfg := cfg) width z.cache) k).isSome = true at draw
    simpa only [widen,Option.isSome_map] using draw

include cover in
omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem touches_device :
    Pr{let z ← device p d n r}[Touches old (deviceTable p d n r z)] ≤ deviceContact known := by
  unfold device realMixed
  rw [NativeRootClient.actual]
  refine (prEvent_bind_le_prEvent_of_support _ _
    (fun q => deviceSignaturePointIn known (preparedSignature q)) _ ?_).trans ?_
  · intro q _ no
    refine prEvent_eq_zero_of_forall_mem_support _ _ (fun z hz hit => ?_)
    rw [support_map] at hz
    obtain ⟨out,hout,rfl⟩ := hz
    obtain ⟨k,prior,cell⟩ := fresh_device_cell p d n r old _ hit
    change (out.cache k).isSome = true at cell
    have away : ∀ c ∈ NativeRootClient.projectedCandidates C enc (project) q, k ≠ c.key := by
      rcases q with ⟨T, _ | body⟩
      · simp [NativeRootClient.projectedCandidates]
      intro c hc eq
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp hc
      subst k
      exact no (cover _ prior)
    rw [RootProgramming.lazy_preserves _ _ hout k away] at cell
    cases cell
  · unfold deviceContact
    split
    · rename_i h
      rw [List.length_eq_zero_iff.mp h]
      refine (prEvent_eq_zero_of_forall_not _ _ ?_).le
      intro q
      cases preparedSignature q <;> simp [deviceSignaturePointIn]
    · exact prepare_signature_known_le C W (admitsDevice p d n r).secretNonzero known

end DeviceBinding.PSFour.Typed.Six
