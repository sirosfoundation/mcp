-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmBoundHit

/-! # Censor collisions for an arbitrary tape-dependent public digest -/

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

variable (d : BindingDigest)
local notation "Q" => C.queries e w nonce d
variable [DecidableEq (Address GT L N D)] (start : Table GT L N D)
private theorem variable_read_flag (ok : C.Valid e w) (t : C.Tape) {z : Trial}
    (h : z ∈ support (C.readPacket e w nonce d cyclic start t)) :
    clash start z ↔ C.keep t.mask = true ∧ Touched start (Q t cyclic) := by
  obtain ⟨eq,_,_,out⟩ := C.read_support e w nonce d cyclic ok start t h
  unfold clash
  cases E : z.1 with
  | none => simp [eq.mp E]
  | some v =>
    have good : C.keep t.mask = true := by
      by_contra hn
      have none := eq.mpr hn
      simp [E] at none
    rw [← (out v E).2.1, and_iff_right good]

private theorem variable_fresh_flag (t : C.Tape) {z : Option V}
    (h : z ∈ support (C.fresh e w nonce d cyclic t)) :
    clash start (completeView start z) ↔ C.keep t.mask = true ∧ Touched start (Q t cyclic) := by
  simp only [fresh,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨a,_,b,_,c,_,rfl⟩ := h
  by_cases H : C.keep t.mask = true <;> simp [H,clash,completeView]


variable (tag : C.Tape → BindingDigest)

noncomputable def readVarying (s : Cache₃) : ProbComp Trial :=
  C.tapes >>= fun t => C.readPacket e w nonce (tag t) cyclic s t

noncomputable def freshVarying : ProbComp (Option V) :=
  C.tapes >>= fun t => C.fresh e w nonce (tag t) cyclic t

local notation "flag" => (clash start (Msg := Msg) (k := k))

theorem variable_censored (ok : C.Valid e w) :
    censor flag <$> C.readVarying e w nonce cyclic tag start =ᵈ
      (censor flag ∘ completeView start) <$> C.freshVarying e w nonce cyclic tag := by
  simp only [readVarying,freshVarying,map_bind]
  refine EvalDistEq.bind_right _ fun t => ?_
  by_cases h : Touched start (C.queries e w nonce (tag t) t cyclic)
  · by_cases good : C.keep t.mask = true
    · refine EvalDistEq.trans (constant_on _ _ none ?_) (constant_on _ _ none ?_).symm
      · intro z hz
        exact ite_eq_left ((C.variable_read_flag e w nonce cyclic (tag t) start ok t hz).mpr ⟨good,h⟩)
      · intro z hz
        exact ite_eq_left ((C.variable_fresh_flag e w nonce cyclic (tag t) start t hz).mpr ⟨good,h⟩)
    · refine EvalDistEq.trans (constant_on _ _ (some (none,start)) ?_)
        (constant_on _ _ (some (none,start)) ?_).symm
      · intro z hz
        rw [readPacket,ite_eq_right good,support_pure,Set.mem_singleton_iff] at hz
        subst z
        rfl
      · intro z hz
        simp only [fresh,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,ite_eq_right good] at hz
        obtain ⟨_,_,_,_,_,_,rfl⟩ := hz
        rfl
  · have clear (i : Fin 3) : start (C.queries e w nonce (tag t) t cyclic i) = none := by
      cases h₀ : start (C.queries e w nonce (tag t) t cyclic i) with
      | none => rfl
      | some a => exact (h ⟨i,by rw [h₀]; rfl⟩).elim
    have E := (C.readPacket_fresh e w nonce (tag t) cyclic start t clear).map (censor flag)
    rw [Functor.map_map] at E
    exact E

theorem variable_probability (ok : C.Valid e w) :
    Pr{let z ← C.readVarying e w nonce cyclic tag start}[flag z] =
      Pr{let t ← C.tapes}[C.keep t.mask = true ∧ Touched start (C.queries e w nonce (tag t) t cyclic)] := by
  have E : flag <$> C.readVarying e w nonce cyclic tag start =ᵈ
      (fun t => C.keep t.mask = true ∧ Touched start (C.queries e w nonce (tag t) t cyclic)) <$> C.tapes := by
    rw [readVarying,map_bind,map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun t => ?_
    exact constant_on _ _ _ (fun z hz => propext (C.variable_read_flag e w nonce cyclic (tag t) start ok t hz))
  simpa only [prEvent_map,id] using E.prEvent_eq id

end DeviceBinding.PSDatePm.Config
