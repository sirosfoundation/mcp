-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnDraw
import DeviceBinding.PSDatePmComparison

/-! # The standard mask adds exactly one pre-device stopping event -/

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

local notation "C₃" => scalar p
local notation "Coins" => PMDirect.Coins BLSScalar 1
local notation "Mask" => Pseudonym.Openings BLSScalar 1
noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

theorem mask_mixture :
    run p d n false =ᵈ PMDirect.mix BLSScalar none (run p d n true) := by
  let read := gated p d n
  let out : ProbComp (Option (Draw p d n)) := pure none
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
    unfold read gated
    rw [ite_eq_right ((C₃).scalar_zero m hm)]
  have original : run p d n false =ᵈ
      (do
        let a ← $ᵗ BLSScalar
        let t ← (C₃).toConfig.tapes
        if a = 0 then out else next t) := by
    change ((C₃).tapes >>= gated p d n) =ᵈ _
    simp only [PSDatePm.Config.tapes,bind_assoc,pure_bind]
    exact (EvalDistEq.bind_right _ step).trans (EvalDistEq.bind_bind_swap _ _
      (fun t a => if a = 0 then out else next t))
  refine original.trans (EvalDistEq.bind_right _ fun a => ?_)
  by_cases ha : a = 0
  · simp only [ha,ite_true]
    exact EvalDistEq.bind_const _ _
  · simp only [ite_eq_right ha,run,tapes,ite_true,PSDatePm.Config.directTapes,bind_assoc,pure_bind]
    exact EvalDistEq.rfl

theorem mask_stop :
    Pr{let x ← run p d n false}[x = none] = (blsOrder : ℝ≥0∞)⁻¹ := by
  have full : Pr{let x ← run p d n true}[x ≠ none] = 1 := by
    apply prEvent_eq_one_of_forall_mem_support
    intro x hx
    unfold run at hx
    erw [mem_support_bind_iff] at hx
    obtain ⟨t,ht,hx⟩ := hx
    have hk := (C₃).direct_support le_rfl p.scope ht
    simp only [gated,hk,ite_true,support_map,Set.mem_image] at hx
    obtain ⟨v,_,rfl⟩ := hx
    exact Option.some_ne_none _
  rw [(mask_mixture p d n).prEvent_eq]
  simpa only [not_not,ZMod.card] using
    PMDirect.exceptional (F := BLSScalar) none (run p d n true) (· ≠ none) (by simp) full

end DeviceBinding.PSFour.Typed.Six
