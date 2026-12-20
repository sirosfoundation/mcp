-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnFinish
import DeviceBinding.PSFourTypedSupplied

/-! # Acceptance for the exact parsed public output, with all four cache cells -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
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

theorem finish_supplied (x : Prefix GT) (hx : x ∈ support runPrefix)
    (t : (S).C.Tape) (keep : (S).C.keep t.mask = true)
    (last : Cache Key A) (K : P256Point) (raw : ByteArray)
    (v : LocalReturn request domain cfg)
    (given : Supplied (cfg := cfg) request domain
      (PS.commitments p.pg id (messages d) t.two.opening) p.pg p.digest n last K raw v)
    (u : Final p GT) (hu : u ∈ support (finish p n e x.2.1 t last v.msg v.head v.responses)) :
    x.2.2.2 = [rawMessages d] ∧ x.2.2.1 = (fun _ => none) ∧ x.2.1.record = rawMessages d ∧
    Checked p n e last x K raw u := by
  obtain ⟨sk,w,σ,log⟩ := x
  obtain ⟨_,hl,hσ,_,_,_,hm,_,_⟩ :=
    HolderPorts.supportedStart S (rawMessages d) after e base (raw_admitted d) hx
  obtain ⟨hs,hn,hp,_,hk,b,cell,check⟩ := given
  unfold finish at hu
  erw [mem_support_bind_iff] at hu
  obtain ⟨⟨a,c⟩,draw,hu⟩ := hu
  erw [support_pure,Set.mem_singleton_iff] at hu
  subst u
  let q := (S).walletQueries e w n t p.cyclic v.msg v.head
  obtain ⟨reads,old⟩ := WordReader.collect_run_support q (carry last) draw
  change ∀ i, c (q i) = some (a i) at reads
  have preserve : ∀ i v, last i = some v → c (.inr i) = some v :=
    fun i v eq => old (.inr i) v eq
  have observed : a 3 = b := by
    have lookup := reads 3
    have dev : q 3 = .inr ((S).codec.mixedHashIn v.msg v.head) := by
      change q (Fin.last 3) = _
      simp only [q,Setup.walletQueries,Fin.lastCases_last]
    rw [dev] at lookup
    exact Option.some.inj (lookup.symm.trans (preserve _ _ cell))
  have tied : PS.commitments (S).C.pg (S).C.pos ((S).C.toConfig.fullVector w) t.two.opening =
      (DeviceCanonicalCodecs.Stmt.decoded (S).codec v.msg).coreCommitments := by
    change PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening = _
    rw [hm,show policy.encode ∘ rawMessages d = messages d from raw_encode d]
    exact hp.symm
  obtain ⟨_,_,_,accepted,keys⟩ := (S).issued_packet e w n t p.cyclic v.msg v.head v.responses
    a base (rawMessages d) after (ready p d) keep hx tied hn (by rw [observed]; exact check)
  refine ⟨hl,hσ,hm,hs,hk,accepted,fun i => ?_,preserve⟩
  exact (congrArg c (keys i)).trans (reads i)

end DeviceBinding.PSFour.Typed.Six
