-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmDirectPrior
import DeviceBinding.PMDirectMix

/-! # What changes when only the pseudonym sampler is replaced

The ordinary wallet has exactly the law of stopping with probability
one over the scalar order and otherwise running the direct wallet.
This is an equality on the entire cache and presentation, at every
initial table. The comparison is for uniform field coins. -/

namespace DeviceBinding.PSDatePm

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

namespace Config

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
local notation "Output" => Packet L N D k Msg
local notation "Decor" => Family.Decorated 2 Output
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

open Session
open AcceptedTranscript.G2 OracleComp OracleSpec ENNReal
open PSDate (Holder)

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Q" => C.queries e w nonce digest

local notation "Trial" => Result GT L N D k Msg
local notation "Draw" => PMDirect.Coins BLSScalar k
local notation "Mask" => Pseudonym.Openings BLSScalar k

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _
variable (h : 1 ≤ k)

variable [DecidableEq (Address GT L N D)] (start : Table GT L N D)

theorem scalar_zero (m : Mask) (zero : PMDirect.value C.pm.scopeScalar m = 0) :
    C.keep m ≠ true := by
  let s : Pseudonym.Statement BLSScalar BlsG1 k :=
    ⟨C.pm.scopePoint,C.pm.scopeScalar,C.pm.basePoint,0,0⟩
  have E : C.second m = PMDirect.value C.pm.scopeScalar m • C.pm.scopePoint :=
    Pseudonym.weighted_sum_eq_polynomial s (fun j => (m j).1)
  simp [keep,E,zero]

theorem mixture :
    C.threeRead e w nonce digest cyclic start =ᵈ
      PMDirect.mix BLSScalar (none,start) (C.direct e w nonce digest cyclic h start) := by
  let read := C.readPacket e w nonce digest cyclic start
  let out : ProbComp Trial := pure (none,start)
  let continuation (t : C.toConfig.Tape) := do
    let r ← $ᵗ Draw
    read (C.drawTape h t r)
  have step (t : C.toConfig.Tape) :
      (($ᵗ Mask) >>= (fun m => read ⟨t,m⟩)) =ᵈ
        (do
          let a ← $ᵗ BLSScalar
          if a = 0 then out else continuation t) := by
    refine PMDirect.split_law h C.pm.scopeScalar
      (fun m => read ⟨t,m⟩) out (fun m hm => ?_)
    unfold read readPacket
    rw [ite_eq_right (C.scalar_zero m hm)]

  have original : C.threeRead e w nonce digest cyclic start =ᵈ
      (do
        let a ← $ᵗ BLSScalar
        let t ← C.toConfig.tapes
        if a = 0 then out else continuation t) := by
    simp only [threeRead,tapes,bind_assoc,pure_bind]
    exact (EvalDistEq.bind_right _ step).trans (EvalDistEq.bind_bind_swap _ _
      (fun t a => if a = 0 then out else continuation t))
  refine original.trans (EvalDistEq.bind_right _ fun a => ?_)
  by_cases ha : a = 0
  · simp only [ha,ite_true]
    exact EvalDistEq.bind_const _ _
  · simp only [ite_eq_right ha,direct,directTapes,bind_assoc,pure_bind]
    exact EvalDistEq.rfl

theorem failure_exact (ok : C.Valid e w) :
    Pr{let z ← C.threeRead e w nonce digest cyclic start}[¬ C.Success e z] =
      (blsOrder : ℝ≥0∞)⁻¹ := by
  have E : ¬ C.Success e (none,start) := by rintro ⟨_,eq,_⟩; cases eq
  have F := C.mixture e w nonce digest cyclic ok.count start
  rw [F.prEvent_eq,PMDirect.exceptional _ _ _ E
    (C.perfect e w nonce digest cyclic ok.count ok start),ZMod.card]

theorem sampler_tv (ok : C.Valid e w) :
    tv (C.threeRead e w nonce digest cyclic start)
      (C.direct e w nonce digest cyclic h start) =
      (blsOrder : ℝ≥0∞)⁻¹ := by
  let : MeasurableSpace Trial := ⊤
  have E : ¬ C.Success e (none,start) := by rintro ⟨_,eq,_⟩; cases eq
  have F := C.mixture e w nonce digest cyclic h start
  have bound := PMDirect.mix_tv (F := BLSScalar) _ _ _ E
    (C.perfect e w nonce digest cyclic h ok start)
  rw [ZMod.card] at bound
  exact (measureETVDist_congr F EvalDistEq.rfl).trans bound

end Config

end DeviceBinding.PSDatePm
