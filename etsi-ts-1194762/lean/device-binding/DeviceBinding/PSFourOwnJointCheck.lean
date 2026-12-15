-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCompare

/-! # Honest joint availability in the two separate wallet experiments at a common nonce -/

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
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

open AnonymousEnrollment G9 G2 G1
variable (b : Parameters) (ex : (Fin 6 → BLSScalar) → BLSScalar) (direct : Bool)
    [DecidableEq GT]
local notation "coins" => (issuedNonce <$> ($ᵗ Fin (2^256) : ProbComp _))
local notation "ps" => fromBbs b
local notation "view" => expose ps d <$> live ps d e base coins direct
local notation "bs" => registeredCheck d e b ex
local notation "avg" => (($ᵗ Fin (2^256) : ProbComp _) >>= fun j => bs (registeredNonce j))

local notation "both" => compareWallets d e base b ex direct
private theorem combined {Y : Type} (joint : ProbComp (Y × Bool))
    (good : Y → Prop) (left : ProbComp Y) (right : ProbComp Bool)
    (a c : ℝ≥0∞)
    (hleft : Prod.fst <$> joint =ᵈ left) (hright : Prod.snd <$> joint =ᵈ right)
    (hb : Pr{let v ← right}[v = false] ≤ a)
    (hp : Pr{let y ← left}[¬ good y] ≤ c) :
    Pr{let z ← joint}[¬ (good z.1 ∧ z.2 = true)] ≤ a + c := by
  rw [← hright.prEvent_eq,prEvent_map] at hb
  rw [← hleft.prEvent_eq,prEvent_map] at hp
  refine le_trans (prEvent_mono joint _ (fun z => z.2 = false ∨ ¬ good z.1) ?_)
    ((prEvent_or_le _ _ _).trans (add_le_add hb hp))
  intro z hz
  cases h : z.2
  · exact .inl rfl
  · exact .inr (fun pass => hz ⟨pass,h⟩)

theorem shared_nonce_failure
    (sign : b.Signable d (ex (messages d)))
    (salt : ∀ m : Nonce,
      FourWalletRetry.FrameSaltFibres (b.context policy.readDisclosed m) b.digest)
    (psSalt : ∀ i ∈ support coins, SaltBound ps i) :
    Pr{let z ← both}[¬ (Verifies ps e z.1 ∧ z.2 = true)] ≤
      (2 ^ 123 : ℝ≥0∞)⁻¹ + (maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹) := by
  exact combined both (Verifies ps e) view avg _ _ (compare_ps d e base b ex direct)
    (compare_bbs d e base b ex direct) (bbsUniform d e b ex sign salt)
    (visibleCompleteness ps d e base coins direct psSalt)

theorem shared_nonce_exists
    (sign : b.Signable d (ex (messages d)))
    (salt : ∀ m : Nonce,
      FourWalletRetry.FrameSaltFibres (b.context policy.readDisclosed m) b.digest)
    (psSalt : ∀ i ∈ support coins, SaltBound ps i) :
    ∃ z ∈ support both, Verifies ps e z.1 ∧ z.2 = true := by
  by_contra no
  have all : Pr{let z ← both}[¬ (Verifies ps e z.1 ∧ z.2 = true)] = 1 :=
    prEvent_eq_one_of_forall_mem_support _ _ (fun z hz h => no ⟨z,hz,h⟩)
  have impossible := (shared_nonce_failure d e base b ex direct sign salt psSalt).trans
    (add_le_add le_rfl (loss_tight direct).le)
  rw [all] at impossible
  refine (not_le_of_gt ?_) impossible
  apply (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

end DeviceBinding.PSFour.Typed.Six
