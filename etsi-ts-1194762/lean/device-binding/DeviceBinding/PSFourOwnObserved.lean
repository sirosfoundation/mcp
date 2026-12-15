-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnIssuer
import DeviceBinding.PSFourOwnVisible
import DeviceBinding.PSFourOwnFreshFields

/-! # Observe the actual two predicates and abort bit from live issuance -/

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

local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "C₃" => scalar p
variable (nonce : ProbComp PluginNonce) (direct : Bool)
abbrev Observed := PS.Public BlsG2 6 × PluginNonce × Option PredicateView

/-- Project only what is present in the released public output. In particular
the key and the request nonce are visible on every stop. -/
def observeFields (x : Visible p GT) : Observed :=
  (x.1,x.2.1,x.2.2.map (fun v => predicates v.1.scalar))

noncomputable def observed :
    ProbComp Observed :=
  observeFields p <$> (expose p d <$> live p d e base nonce direct)

noncomputable def fieldBranch (w : PSDate.Holder 6 RawIssuerMessage)
    (t : (scalar p).Tape) : ProbComp (Option PredicateView) :=
  gated p d n t >>= fun o => Option.map (fields p (GT := GT)) <$> post p d n e w o

theorem observed_eq :
    observed p d e base nonce direct =ᵈ (do
      let k ← (J).keyGen
      let v ← (J).draw k
      let i ← nonce
      let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
      let y ← tapes p direct >>= fieldBranch p d i e w
      pure (PS.publicKey p.base k,i,y)) := by
  unfold observed live staged
  rw [draw_law]
  simp only [map_bind,bind_assoc,pure_bind,bind_map_left]
  refine EvalDistEq.bind_right _ fun k => ?_
  refine EvalDistEq.bind_right _ fun v => ?_
  refine EvalDistEq.bind_right _ fun i => ?_
  let w := (C₃).toConfig.issuedHolder base (rawMessages d) k v
  simp only [run,fieldBranch,bind_assoc,bind_map_left]
  refine EvalDistEq.bind_right _ fun t => ?_
  refine EvalDistEq.bind_right _ fun o => ?_
  erw [submit_eq p d i e w rfl o]
  simp only [map_eq_bind_pure_comp,bind_assoc]
  refine EvalDistEq.bind_right _ fun out => ?_
  cases out <;> exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
