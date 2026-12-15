-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnCacheFee
import DeviceBinding.PSFourOwnRetain
import DeviceBinding.PSFourOwnPublicKernel

/-! # A public retained-cache sampler extending the released view exactly -/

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

local notation "C₃" => scalar p
variable (direct : Bool)

/-- Simulate all four proofs, the entire attempted table, and every
visible failure, with the same code for every device secret. -/
noncomputable def simulateCache : CacheSimulator p GT :=
  fun pk i => publicThree p i e base direct pk >>= cacheExpand p i

theorem scalar_cache_step
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ) :
    let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
    (uncut p n e w direct >>= cacheExpand p n) =ᵈ
      simulateCache p e base direct (PS.publicKey p.base k) n :=
  (public_three_eq p d n e base direct gen k v).bind_left _

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem collapse (x : Option (ScalarView GT)) :
    collectFinal p <$> cacheExpand p n x = expand p n x := by
  cases x with
  | none => simp [cacheExpand,expand,collectFinal]
  | some s =>
    simp only [cacheExpand,cacheAfter,expand,simulateAfter,map_bind]
    refine bind_congr fun z => ?_
    unfold dispatchRetained
    rw [Functor.map_map]
    have eq : (fun a => collectFinal p (GT := GT) (retain p n s.1.1.commitments z a)) = id := by
      funext y
      cases y <;> rfl
    rw [eq,id_map]

theorem same_public (pk : PS.Public BlsG2 6) :
    collectFinal p <$> simulateCache p e base direct pk n =
      simulateFour p e base direct pk n := by
  unfold simulateCache simulateFour
  rw [map_bind]
  exact bind_congr (collapse p n)

end DeviceBinding.PSFour.Typed.Six
