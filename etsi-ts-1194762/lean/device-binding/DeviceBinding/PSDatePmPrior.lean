-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmHit
import Socket.Credential.Censor

/-! # Simulation with a history and genuine early aborts

Erase just the releases that would overwrite a prior cell. The erased
experiments have identical laws. The simulator maps an erasure to
a pre-read abort and returns the unchanged starting cache. A genuine
early abort never incurs a prior-cell charge. -/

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

open AcceptedTranscript.G2 OracleComp OracleSpec ENNReal
open PSDate (Holder)

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "Addr" => Address GT L N D
local notation "Cache₃" => Table GT L N D
local notation "V" => View GT L N D k Msg
local notation "Q" => C.queries e w nonce digest
abbrev Result (GT : Type) (L N D k : ℕ) (Msg : Type) :=
  Option (View GT L N D k Msg) × Table GT L N D

local notation "Trial" => Result GT L N D k Msg

open Session

def clash (start : Cache₃) (z : Trial) : Prop :=
  match z.1 with
  | none => False
  | some v => Touched start v.2

instance decTouched (start : Cache₃) (q : Fin 3 → Addr) : Decidable (Touched start q) := by
  unfold Touched
  infer_instance

instance decClash (start : Cache₃) (z : Trial) : Decidable (clash start z) := by
  unfold clash
  cases z.1 <;> simp only <;> infer_instance

theorem constant_on {A B : Type} (p : ProbComp A) (f : A → B) (b : B)
    (h : ∀ a ∈ support p, f a = b) :
    f <$> p =ᵈ (pure b : ProbComp B) := by
  refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.map_const p b)
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  have E := bind_congr_of_forall_mem_support p
    (f := pure ∘ f) (g := fun _ => pure b) (fun x hx => congrArg pure (h x hx))
  rw [E]
  exact EvalDistEq.rfl

variable [DecidableEq (Address GT L N D)] (start : Table GT L N D)

private theorem read_flag (ok : C.Valid e w) (t : C.Tape) {z : Trial}
    (h : z ∈ support (C.readPacket e w nonce digest cyclic start t)) :
    clash start z ↔ C.keep t.mask = true ∧ Touched start (Q t cyclic) := by
  obtain ⟨eq,_,_,out⟩ := C.read_support e w nonce digest cyclic ok start t h
  unfold clash
  cases E : z.1 with
  | none => simp [eq.mp E]
  | some v =>
    have good : C.keep t.mask = true := by
      by_contra hn
      have none := eq.mpr hn
      simp [E] at none
    rw [← (out v E).2.1, and_iff_right good]

private theorem fresh_flag (t : C.Tape) {z : Option V}
    (h : z ∈ support (C.fresh e w nonce digest cyclic t)) :
    clash start (completeView start z) ↔ C.keep t.mask = true ∧ Touched start (Q t cyclic) := by
  simp only [fresh,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨a,_,b,_,c,_,rfl⟩ := h
  by_cases H : C.keep t.mask = true <;> simp [H,clash,completeView]

local notation "flag" => (clash start (Msg := Msg) (k := k))

theorem censored (ok : C.Valid e w) :
    censor flag <$> C.threeRead e w nonce digest cyclic start =ᵈ
      (censor flag ∘ completeView start) <$> C.play e w nonce digest cyclic := by
  simp only [threeRead,play,map_bind]
  refine EvalDistEq.bind_right _ fun t => ?_
  by_cases h : Touched start (Q t cyclic)
  · by_cases good : C.keep t.mask = true
    · refine EvalDistEq.trans (constant_on _ _ none ?_) (constant_on _ _ none ?_).symm
      · intro z hz
        exact ite_eq_left ((C.read_flag e w nonce digest cyclic start ok t hz).mpr ⟨good,h⟩)
      · intro z hz
        exact ite_eq_left ((C.fresh_flag e w nonce digest cyclic start t hz).mpr ⟨good,h⟩)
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
  · have clear (i : Fin 3) : start (Q t cyclic i) = none := by
      cases h₀ : start (Q t cyclic i) with
      | none => rfl
      | some a => exact (h ⟨i,by rw [h₀]; rfl⟩).elim
    have E := (C.readPacket_fresh e w nonce digest cyclic start t clear).map (censor flag)
    rw [Functor.map_map] at E
    exact E

theorem clash_probability (ok : C.Valid e w) :
    Pr{let z ← C.threeRead e w nonce digest cyclic start}[flag z] =
      Pr{let t ← C.tapes}[C.keep t.mask = true ∧ Touched start (Q t cyclic)] := by
  have E : flag <$> C.threeRead e w nonce digest cyclic start =ᵈ
      (fun t => C.keep t.mask = true ∧ Touched start (Q t cyclic)) <$> C.tapes := by
    rw [threeRead,map_bind,map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun t => ?_
    exact constant_on _ _ _ (fun z hz => propext (C.read_flag e w nonce digest cyclic start ok t hz))
  simpa only [prEvent_map,id] using E.prEvent_eq id

noncomputable def simulateAfter (p : Public L D Msg) : ProbComp Trial :=
  (defaultOn flag (none,start) ∘ completeView start) <$> C.simulator e cyclic base p

theorem stopped (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    defaultOn flag (none,start) <$> C.threeRead e w nonce digest cyclic start =ᵈ
      C.simulateAfter e cyclic base start (C.visible w nonce digest) := by
  have E := (C.censored e w nonce digest cyclic start ok).map (fun v => v.getD (none,start))
  rw [Functor.map_map,Functor.map_map] at E
  exact E.trans ((C.privacy e w nonce digest cyclic base gen ok).map _)

theorem exact_prior (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    tv (C.threeRead e w nonce digest cyclic start)
      (C.simulateAfter e cyclic base start (C.visible w nonce digest)) =
        Pr{let t ← C.tapes}[C.keep t.mask = true ∧ Touched start (Q t cyclic)] := by
  let : MeasurableSpace Trial := ⊤
  refine Eq.trans ?_ (C.clash_probability e w nonce digest cyclic start ok)
  refine Eq.trans ?_ (tv_defaultOn flag _ (none,start) not_false)
  exact measureETVDist_congr EvalDistEq.rfl (C.stopped e w nonce digest cyclic base start gen ok).symm

theorem prior_privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) {prior : Finset Addr} (h : C.Covers start nonce digest prior) :
    tv (C.threeRead e w nonce digest cyclic start)
      (C.simulateAfter e cyclic base start (C.visible w nonce digest)) ≤
        (prior.card : ℝ≥0∞) / blsOrder :=
  (C.exact_prior e w nonce digest cyclic base start gen ok).trans_le
    (C.touched_le e w nonce digest cyclic start ok.count h)

include base in
theorem prior_twoCredentials (gen : Function.Surjective fun a : BLSScalar => a • base)
    (w' : Holder L Msg) (ok : C.Valid e w) (ok' : C.Valid e w')
    (key : w.key = w'.key) (same : ∀ i, w.record (C.rev i) = w'.record (C.rev i))
    (scope : C.nym w = C.nym w')
    {prior : Finset Addr} (h : C.Covers start nonce digest prior) :
    tv (C.threeRead e w nonce digest cyclic start)
      (C.threeRead e w' nonce digest cyclic start) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  refine (tv_of_censor flag ?_).trans ((C.clash_probability e w nonce digest cyclic start ok).trans_le
    (C.touched_le e w nonce digest cyclic start ok.count h))
  exact (C.censored e w nonce digest cyclic start ok).trans
    (((C.twoCredentials e w nonce digest cyclic base gen w' ok ok' key same scope).map
      (censor flag ∘ completeView start)).trans (C.censored e w' nonce digest cyclic start ok').symm)

end Config

end DeviceBinding.PSDatePm
