-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnWords
import DeviceBinding.PSFourOwnThreeReplies
import DeviceBinding.PSFourOwnFreshFields

/-! # Read the PS, DATE and PM packet with their three real wide replies -/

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
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (last : Cache Key (MixedChallenge .sharedBit 4 cfg.reps cfg.bc))
    (v : LocalReturn request domain cfg)
local notation "tag" => PSDatePm.Config.onTape (scalar p) w (hashVector p) t

noncomputable def finalScalar (u : Final p GT) : ScalarView GT :=
  (C₃).display e (u.1.scalar, fun i => (u.2.1 i.castSucc).1)

theorem finish_triple (cl : Clean last) (K : P256Point) (raw : ByteArray)
    (valid : (C₃).Valid e w) (rec₁ : w.record = rawMessages d)
    (given : Supplied (cfg := cfg) request domain
      (PS.commitments p.pg id (messages d) t.two.opening) p.pg p.digest n last K raw v) :
    finalScalar p e <$> finish p n e w t last v.msg v.head v.responses =ᵈ
      threeWords p n e w t := by
  let q := (S).walletQueries e w n t p.cyclic v.msg v.head
  have eq : (S).digest (DeviceCanonicalCodecs.Stmt.decoded (S).codec v.msg).env = tag := by
    change p.digest (DeviceCanonicalCodecs.Stmt.decoded (installed (reps := cfg.reps) request domain) v.msg).env =
      hashVector p (PS.commitments p.pg id (policy.encode ∘ w.record) t.two.opening)
    rw [given.2.2.2.1,rec₁,show policy.encode ∘ rawMessages d = messages d from raw_encode d]
    rfl
  obtain ⟨c₁,c₂,d₁,d₂,d₃⟩ := predicate_addresses p n e w t last v.msg v.head cl
  have marg := first_three q (carry last) (fun x y z =>
    triple p n e w t x.1 y.1 z.1) rfl c₁ c₂ d₁ d₂ d₃
  unfold finish
  rw [map_bind]
  refine EvalDistEq.trans ?_ (marg.trans (padded_three p n e w t))
  rw [map_eq_bind_pure_comp]
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [map_pure]
  change pure ((C₃).display e ((C₃).answer w n
    ((S).digest (DeviceCanonicalCodecs.Stmt.decoded (S).codec v.msg).env) t p.cyclic
    (fun i => (z.1 i.castSucc).1))) =ᵈ _
  have reindex : (fun i : Fin 3 => (z.1 i.castSucc).1) =
      PSDatePm.Config.words (z.1 0).1 (z.1 1).1 (z.1 2).1 := by
    funext j
    fin_cases j <;> rfl
  rw [eq,reindex]
  let ω := PSDatePm.Config.words (z.1 0).1 (z.1 1).1 (z.1 2).1
  have same := funext fun j => (C₃).readback e w n tag t p.cyclic valid ω j
  unfold PSDatePm.Config.display
  simp only [ω] at same
  rw [same]
  exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
