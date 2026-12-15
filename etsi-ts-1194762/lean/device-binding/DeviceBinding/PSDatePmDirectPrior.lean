-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmDirect

/-! # A history for the nonidentity alternative

The public fallback is used only by the simulator on a hit. Honest
outputs always verify. One projection of the retained transcript
suffices to price the prior exposure for both honest credentials. -/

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

theorem direct_subset : support (C.directTapes h) ⊆ support C.tapes := by
  intro t ht
  simp only [directTapes,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at ht
  obtain ⟨x,hx,b,_,rfl⟩ := ht
  simp only [tapes,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,support_uniformSample]
  exact ⟨x,hx,_,Set.mem_univ _,rfl⟩

theorem same_openings :
    (fun t => t.two.opening) <$> C.directTapes h =ᵈ (fun t => t.two.opening) <$> C.tapes := by
  simp only [directTapes,tapes,map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun t => ?_
  exact (EvalDistEq.bind_const ($ᵗ Draw) (pure t.opening)).trans
    (EvalDistEq.bind_const ($ᵗ Mask) (pure t.opening)).symm

theorem direct_cell (x : Addr) :
    Pr{let t ← C.directTapes h}[∃ i, Q t cyclic i = x] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases hit : ∃ t i, Q t cyclic i = x
  · obtain ⟨u,i',hi'⟩ := hit
    let j : Fin k := ⟨0,h⟩
    let a := C.coordinate j i'
    refine (prEvent_mono _ _ (fun t => t.two.opening a = u.two.opening a) ?_).trans ?_
    · rintro t ⟨i,hi⟩
      exact C.query_opening e w nonce digest cyclic j (hi.trans hi'.symm)
    have E := (C.same_openings h).prEvent_eq (fun op => op a = u.two.opening a)
    simp only [prEvent_map] at E
    exact E.trans_le (C.one_blinding _ _)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun t ht => hit ⟨t,ht⟩)).trans_le zero_le

variable [DecidableEq (Address GT L N D)] (start : Table GT L N D)
local notation "flag" => (clash start (Msg := Msg) (k := k))

theorem direct_ok (ok : C.Valid e w) {z : Trial}
    (mem : z ∈ support (C.direct e w nonce digest cyclic h start)) :
    C.Correct e nonce digest start z := by
  rw [direct,mem_support_bind_iff] at mem
  obtain ⟨t,ht,out⟩ := mem
  apply C.after_ok e w nonce digest cyclic start ok
  rw [threeRead,mem_support_bind_iff]
  exact ⟨t,C.direct_subset h ht,out⟩

private theorem read_flag_alt (ok : C.Valid e w) (t : C.Tape) {z : Trial}
    (hz : z ∈ support (C.readPacket e w nonce digest cyclic start t)) :
    clash start z ↔ C.keep t.mask = true ∧ Touched start (Q t cyclic) := by
  obtain ⟨eq,_,_,release⟩ := C.read_support e w nonce digest cyclic ok start t hz
  unfold clash
  cases E : z.1 with
  | none => simp [eq.mp E]
  | some v =>
    have good : C.keep t.mask = true := by
      by_contra hn
      have empty := eq.mpr hn
      simp [E] at empty
    rw [← (release v E).2.1,and_iff_right good]

theorem direct_hit (ok : C.Valid e w) {prior : Finset Addr} (cover : C.Covers start nonce digest prior) :
    Pr{let z ← C.direct e w nonce digest cyclic h start}[flag z] ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  have E : flag <$> C.direct e w nonce digest cyclic h start =ᵈ
      (fun t => C.keep t.mask = true ∧ Touched start (Q t cyclic)) <$> C.directTapes h := by
    rw [direct,map_bind,map_eq_bind_pure_comp]
    refine EvalDistEq.bind_right _ fun t => ?_
    exact constant_on _ _ _ (fun z hz => propext (C.read_flag_alt e w nonce digest cyclic start ok t hz))
  have prob := E.prEvent_eq id
  simp only [prEvent_map,id] at prob
  rw [prob,div_eq_mul_inv]
  refine (prEvent_mono _ _ (fun t => ∃ x ∈ prior, ∃ i, Q t cyclic i = x) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _
      (fun x _ => C.direct_cell e w nonce digest cyclic h x))
  rintro t ⟨_,i,hi⟩
  exact ⟨_,cover _ (C.query_inScope e w nonce digest cyclic t i) hi,i,rfl⟩

theorem direct_censored (ok : C.Valid e w) :
    censor flag <$> C.direct e w nonce digest cyclic h start =ᵈ
      (censor flag ∘ completeView start) <$> C.directPlay e w nonce digest cyclic h := by
  simp only [direct,directPlay,map_bind,directTapes,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b => ?_
  let t := C.drawTape h a b
  have good : C.keep t.mask = true := C.always_keep h ok.op a b
  by_cases hit : Touched start (Q t cyclic)
  · refine EvalDistEq.trans (constant_on _ _ none ?_) (constant_on _ _ none ?_).symm
    · intro z hz
      exact ite_eq_left ((C.read_flag_alt e w nonce digest cyclic start ok t hz).mpr ⟨good,hit⟩)
    · intro z hz
      change z ∈ support (C.fresh e w nonce digest cyclic t) at hz
      simp only [fresh,mem_support_bind_iff,support_pure,Set.mem_singleton_iff,good,ite_true] at hz
      obtain ⟨_,_,_,_,_,_,rfl⟩ := hz
      exact ite_eq_left hit
  · have clear (i : Fin 3) : start (Q t cyclic i) = none := by
      cases h₀ : start (Q t cyclic i) with
      | none => rfl
      | some a => exact (hit ⟨i,by rw [h₀]; rfl⟩).elim
    have E := (C.readPacket_fresh e w nonce digest cyclic start t clear).map (censor flag)
    rw [Functor.map_map] at E
    exact E

noncomputable def directAfter (p : Public L D Msg) : ProbComp Trial :=
  (defaultOn flag (none,start) ∘ completeView start) <$> C.directSim e cyclic base h p

theorem direct_stopped (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    defaultOn flag (none,start) <$> C.direct e w nonce digest cyclic h start =ᵈ
      C.directAfter e cyclic base h start (C.visible w nonce digest) := by
  have E := (C.direct_censored e w nonce digest cyclic h start ok).map (fun v => v.getD (none,start))
  rw [Functor.map_map,Functor.map_map] at E
  exact E.trans ((C.direct_privacy e w nonce digest cyclic base h gen ok).map _)

theorem direct_prior (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) {prior : Finset Addr} (cover : C.Covers start nonce digest prior) :
    tv (C.direct e w nonce digest cyclic h start)
      (C.directAfter e cyclic base h start (C.visible w nonce digest)) ≤
        (prior.card : ℝ≥0∞) / blsOrder := by
  let : MeasurableSpace Trial := ⊤
  refine Eq.trans_le ?_ (C.direct_hit e w nonce digest cyclic h start ok cover)
  refine Eq.trans ?_ (tv_defaultOn flag _ (none,start) not_false)
  exact measureETVDist_congr EvalDistEq.rfl
    (C.direct_stopped e w nonce digest cyclic base h start gen ok).symm

include base in
theorem direct_two (gen : Function.Surjective fun a : BLSScalar => a • base)
    (u : Holder L Msg) (ok : C.Valid e w) (ok' : C.Valid e u)
    (same : C.visible w nonce digest = C.visible u nonce digest)
    {prior : Finset Addr} (cover : C.Covers start nonce digest prior) :
    tv (C.direct e w nonce digest cyclic h start)
      (C.direct e u nonce digest cyclic h start) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  refine (tv_of_censor flag ?_).trans (C.direct_hit e w nonce digest cyclic h start ok cover)
  have both := C.direct_privacy e w nonce digest cyclic base h gen ok
  rw [same] at both
  have play := both.trans (C.direct_privacy e u nonce digest cyclic base h gen ok').symm
  exact (C.direct_censored e w nonce digest cyclic h start ok).trans
    ((play.map (censor flag ∘ completeView start)).trans
      (C.direct_censored e u nonce digest cyclic h start ok').symm)

theorem directSim_ok (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) {z : Trial}
    (hz : z ∈ support (C.directAfter e cyclic base h start (C.visible w nonce digest))) :
    C.Correct e nonce digest start z := by
  have H := C.direct_stopped e w nonce digest cyclic base h start gen ok
  have hh : Pr{let x ← C.directAfter e cyclic base h start (C.visible w nonce digest)}[
      C.Correct e nonce digest start x] = 1 := by
    rw [← H.prEvent_eq,prEvent_eq_one_iff]
    intro x hx
    rw [support_map] at hx
    obtain ⟨a,ha,rfl⟩ := hx
    unfold Session.defaultOn Session.censor
    split
    · exact ⟨fun _ _ h => h,fun _ h => h.mono (Nat.le_add_right _ _),rfl⟩
    · exact C.direct_ok e w nonce digest cyclic h start ok ha
  exact (prEvent_eq_one_iff _ _).mp hh z hz

end Config

end DeviceBinding.PSDatePm
