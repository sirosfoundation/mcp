-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnWords
import DeviceBinding.PSFourOwnMixture

/-! # Separate PM stops from the unfiltered scalar law on the recomputed digest -/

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
local notation "Coins" => PMDirect.Coins BLSScalar 1
local notation "Mask" => Pseudonym.Openings BLSScalar 1
noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

variable (w : PSDate.Holder 6 RawIssuerMessage)
noncomputable def uncut (direct : Bool) : ProbComp (Option (ScalarView GT)) :=
  tapes p direct >>= fun t => (C₃).fresh e w n ((C₃).onTape w (hashVector p) t) p.cyclic t

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem uncut_mixture :
    uncut p n e w false =ᵈ PMDirect.mix BLSScalar none (uncut p n e w true) := by
  let read := fun t => (C₃).fresh e w n ((C₃).onTape w (hashVector p) t) p.cyclic t
  let out : ProbComp (Option (ScalarView GT)) := pure none
  let next (t : (C₃).toConfig.Tape) := do
    let r ← $ᵗ Coins
    read ((C₃).drawTape le_rfl t r)
  have step (t : (C₃).toConfig.Tape) :
      (($ᵗ Mask) >>= (fun m => read ⟨t,m⟩)) =ᵈ
        (do
          let a ← $ᵗ BLSScalar
          if a = 0 then out else next t) := by
    refine PMDirect.split_law le_rfl (C₃).pm.scopeScalar
      (fun m => read ⟨t,m⟩) out (fun m hm => ?_)
    refine (fresh_at p n e w ⟨t,m⟩).trans ?_
    rw [ite_eq_right ((C₃).scalar_zero m hm)]
  have original : uncut p n e w false =ᵈ
      (do
        let a ← $ᵗ BLSScalar
        let t ← (C₃).toConfig.tapes
        if a = 0 then out else next t) := by
    change ((C₃).tapes >>= read) =ᵈ _
    simp only [PSDatePm.Config.tapes,bind_assoc,pure_bind]
    exact (EvalDistEq.bind_right _ step).trans (EvalDistEq.bind_bind_swap _ _
      (fun t a => if a = 0 then out else next t))
  refine original.trans (EvalDistEq.bind_right _ fun a => ?_)
  by_cases ha : a = 0
  · simp only [ha,ite_true]
    exact EvalDistEq.bind_const _ _
  · simp only [ite_eq_right ha,uncut,tapes,ite_true,PSDatePm.Config.directTapes,bind_assoc,pure_bind]
    exact EvalDistEq.rfl

end DeviceBinding.PSFour.Typed.Six
