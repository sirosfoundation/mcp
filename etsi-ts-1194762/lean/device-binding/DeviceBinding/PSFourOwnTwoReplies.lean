-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFinish

/-! # Two fresh middle reads in a four-entry word collector -/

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

/-- Marginal of the two predicate replies. There is no assumption
on the final lookup or on the previous state of the first address. -/
theorem two_middle (q : Fin 4 → Addr) (c : Cache Addr Reply) (f : Reply → Reply → Y)
    (first : c (q 1) = none) (second : c (q 2) = none)
    (a : q 1 ≠ q 0) (b : q 2 ≠ q 0) (h : q 2 ≠ q 1) :
    (fun z => f (z.1 1) (z.1 2)) <$>
      (simulateQ Socket.roImpl (WordReader.collect q)).run c =ᵈ
      (do let x ← $ᵗ Reply
          let y ← $ᵗ Reply
          pure (f x y)) := by
  rw [splitReads]
  simp only [map_bind,map_pure]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ((Socket.roStep (q 0)).run c) _)
  apply EvalDistEq.bind_congr_of_support
  intro u hu
  have two : u.2 (q 1) = none ∧ u.2 (q 2) = none := by
    cases t : c (q 0) with
    | none =>
      rw [Socket.roStep_run_fresh _ _ t,support_map] at hu
      obtain ⟨v,_,rfl⟩ := hu
      exact ⟨(Function.update_of_ne a _ _).trans first,(Function.update_of_ne b _ _).trans second⟩
    | some v =>
      rw [Socket.Derived.roStep_run_cached _ _ t,support_pure,Set.mem_singleton_iff] at hu
      subst u
      exact ⟨first,second⟩
  rw [splitReads]
  erw [Socket.roStep_run_fresh _ _ two.1]
  rw [bind_map_left,bind_assoc]
  refine EvalDistEq.bind_right _ fun x => ?_
  have next : (Function.update u.2 (q 1) (some x)) (q 2) = none :=
    (Function.update_of_ne h _ _).trans two.2
  rw [splitReads]
  erw [Socket.roStep_run_fresh _ _ next]
  rw [bind_map_left,bind_assoc]
  simp only [bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun y => ?_
  exact EvalDistEq.bind_const
    ((simulateQ Socket.roImpl (WordReader.collect (fun i : Fin 1 => q i.succ.succ.succ))).run
      (Function.update (Function.update u.2 (q 1) (some x)) (q 2) (some y)))
    (pure (f x y))
end

end DeviceBinding.PSFour.Typed.Six
