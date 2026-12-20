-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnThreeReplies

/-! # Recover the entire mixed cache from three fresh replies and one genuine lookup -/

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

section
variable {Addr Reply Y : Type} [DecidableEq Addr] [SampleableType Reply]

private theorem splitReads {m : ℕ} (keys : Fin (m+1) → Addr)
    (c : Cache Addr Reply) :
    (simulateQ Socket.roImpl (WordReader.collect keys)).run c = (do
      let a ← (Socket.roStep (keys 0)).run c
      let rest ← (simulateQ Socket.roImpl (WordReader.collect (fun i => keys i.succ))).run a.2
      pure (Fin.cons a.1 rest.1, rest.2)) := by
  simp only [WordReader.collect,Star.seqFin,WordReader.ask,simulateQ_bind,simulateQ_spec_query,
    Socket.roImpl,StateT.run_bind,simulateQ_pure,StateT.run_pure]


def lastRead (addr : Fin 3 → Addr) (key : Addr) (c : Cache Addr Reply)
    (x y z : Reply) : ProbComp ((Fin 4 → Reply) × Cache Addr Reply) := do
  let c₀ := Function.update c (addr 0) (some x)
  let c₁ := Function.update c₀ (addr 1) (some y)
  let c₂ := Function.update c₁ (addr 2) (some z)
  let u ← (simulateQ Socket.roImpl (WordReader.collect (fun _ : Fin 1 => key))).run c₂
  pure (Fin.cons x (Fin.cons y (Fin.cons z u.1)),u.2)

/-- Execute the last query against the real table after writing three
fresh cells. The fourth address has no freshness hypothesis. -/
theorem first_three_cache (q : Fin 4 → Addr) (c : Cache Addr Reply)
    (first : c (q 0) = none) (second : c (q 1) = none) (third : c (q 2) = none)
    (a : q 1 ≠ q 0) (b : q 2 ≠ q 0) (h : q 2 ≠ q 1) :
    (simulateQ Socket.roImpl (WordReader.collect q)).run c = (do
      let x ← $ᵗ Reply
      let y ← $ᵗ Reply
      let z ← $ᵗ Reply
      lastRead (fun i : Fin 3 => q i.castSucc) (q 3) c x y z) := by
  rw [splitReads,Socket.roStep_run_fresh _ _ first,bind_map_left]
  refine bind_congr_of_forall_mem_support _ fun x _ => ?_
  have next : (Function.update c (q 0) (some x)) (q 1) = none :=
    (Function.update_of_ne a _ _).trans second
  rw [splitReads]
  erw [Socket.roStep_run_fresh _ _ next]
  rw [bind_map_left,bind_assoc]
  refine bind_congr_of_forall_mem_support _ fun y _ => ?_
  have last : (Function.update (Function.update c (q 0) (some x)) (q 1) (some y)) (q 2) = none := by
    rw [Function.update_of_ne h,Function.update_of_ne b,third]
  rw [splitReads]
  erw [Socket.roStep_run_fresh _ _ last]
  rw [bind_map_left,bind_assoc]
  have k : (fun i : Fin 1 => q i.succ.succ.succ) = fun _ => q 3 := by
    funext j
    fin_cases j
    rfl
  simp only [k,bind_assoc,pure_bind,lastRead]
  rfl
end

end DeviceBinding.PSFour.Typed.Six
