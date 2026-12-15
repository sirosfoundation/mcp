-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmPrior

/-! # One prior-cell allowance even when the new digest depends on fresh commitments -/

namespace DeviceBinding.PSDatePm.Config

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal Session
open PSDate (Holder)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (w : Holder L Msg) (nonce : PluginNonce) (digest : (Fin N → BlsG1) → BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Trial" => Result GT L N D k Msg
local notation "Decor" => Family.Decorated 2 (Packet L N D k Msg)

variable (tag : C.Tape → BindingDigest)
local notation "Q" => fun t => C.queries e w nonce (tag t) t cyclic

/-- The selected digest may depend on the complete tape. An equal
old key still forces one coordinate of the new opening. -/
theorem variable_cell (count : 1 ≤ k) (x : Addr) :
    Pr{let t ← C.tapes}[∃ i, (Q) t i = x] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ t i, (Q) t i = x
  · obtain ⟨u,i',hi'⟩ := h
    let j : Fin k := ⟨0,count⟩
    let a := C.coordinate j i'
    refine (prEvent_mono _ _ (fun t => t.two.opening a = u.two.opening a) ?_).trans
      (C.one_blinding _ _)
    rintro t ⟨i,hi⟩
    have eq : C.queries e w nonce (tag t) t cyclic i = C.queries e w nonce (tag u) u cyclic i' := hi.trans hi'.symm
    have left := C.query_inScope e w nonce (tag t) cyclic t i
    rw [eq] at left
    have same := (C.scope_unique left (C.query_inScope e w nonce (tag u) cyclic u i')).2
    rw [same] at eq
    exact C.query_opening e w nonce (tag u) cyclic j eq
  exact (prEvent_eq_zero_of_forall_not _ _ (fun t ht => h ⟨t,ht⟩)).trans_le zero_le

/-- Cover all digests at this nonce before drawing any new coins. -/
theorem variable_touched (start : Cache₃) (count : 1 ≤ k) {prior : Finset Addr}
    (h : ∀ d, C.Covers start nonce d prior) :
    Pr{let t ← C.tapes}[C.keep t.mask = true ∧ Touched start ((Q) t)] ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  rw [div_eq_mul_inv]
  refine (prEvent_mono _ _ (fun t => ∃ x ∈ prior, ∃ i, (Q) t i = x) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _
      (fun x _ => C.variable_cell e w nonce cyclic tag count x))
  rintro t ⟨_,i,hi⟩
  exact ⟨_,h _ _ (C.query_inScope e w nonce (tag t) cyclic t i) hi,i,rfl⟩

end DeviceBinding.PSDatePm.Config
