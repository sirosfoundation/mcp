-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDateAdaptive

/-! # Repeated presentations for disjoint requests

No new queries between calls. A presentation cannot occupy an address
of a later request when their scopes are disjoint. In particular, at
fixed configuration, changing just the nonce or just the digest is
enough. The entire cache is threaded through the sequence. -/

namespace DeviceBinding.PSDate.Repeated

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec ENNReal MeasureTheory
open Config Session

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {S A Msg GT : Type}

local notation "Cache₂" => Table GT L N D
local notation "Addr" => Address GT L N D
local notation "Query" => Request L N D Msg
local notation "Y" => Option (View GT L N D Msg)
local notation "Steps" => List (Step S Cache₂ Query Y)
local notation "Rounds" => List (Round S Addr FieldWord Query Y)
local notation "Log" => History S Cache₂ Query Y

variable [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : BlsG1) (w u : Holder L Msg)

def Apart (GT : Type) (r v : Query) : Prop :=
  ∀ x : Address GT L N D, r.cfg.InScope r.data.nonce r.data.digest x →
    ¬ v.cfg.InScope v.data.nonce v.data.digest x

omit [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem different_request (r v : Query) (cfg : r.cfg = v.cfg)
    (diff : (r.data.nonce,r.data.digest) ≠ (v.data.nonce,v.data.digest)) :
    Apart GT r v := by
  intro x hr hv
  rw [← cfg] at hv
  exact diff (Prod.ext (r.cfg.scope_unique hr hv).1 (r.cfg.scope_unique hr hv).2)

def next (r : Query) : Step Unit Cache₂ Query Y :=
  ⟨fun _ t => pure (r,(),t),fun _ _ _ => ()⟩

omit [DecidableEq (Address GT L N D)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem fresh_list (right : Kernel Query Cache₂ Y) (ok : Query → Prop)
    (kept : ∀ r, ok r → ∀ t, ∀ z ∈ support (right r t), ∀ x,
      ¬ r.cfg.InScope r.data.nonce r.data.digest x → z.2 x = t x)
    (rs : List Query) (t : Cache₂) (valid : ∀ r ∈ rs, ok r) (clean : ∀ r ∈ rs, Fresh r t)
    (apart : rs.Pairwise (Apart GT)) :
    OnPath right (fun r u => ok r ∧ Fresh r u) (rs.map next) () t := by
  induction rs generalizing t with
  | nil => trivial
  | cons r rs ih =>
    rw [List.pairwise_cons] at apart
    simp only [List.map_cons,OnPath,next,support_pure,Set.mem_singleton_iff]
    intro q hq
    subst q
    have vr := valid r (List.mem_cons_self ..)
    refine ⟨⟨vr,clean _ (List.mem_cons_self ..)⟩,?_⟩
    intro z hz
    refine ih z.2 (fun a ha => valid a (List.mem_cons_of_mem _ ha)) ?_ apart.2
    intro a ha x hx
    exact (kept r vr t z hz x (fun hr => apart.1 a ha x hr hx)).trans
      (clean a (List.mem_cons_of_mem _ ha) x hx)

theorem sequence_privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (rs : List Query) (t : Cache₂) (valid : ∀ r ∈ rs, Eligible e w r)
    (clean : ∀ r ∈ rs, Fresh r t) (apart : rs.Pairwise (Apart GT)) :
    run (real e w) (rs.map next) () t =ᵈ run (publicSim e base) (rs.map next) () t := by
  refine freshPrivacy e base w gen _ _ _ (fresh_list _ _ ?_ _ t valid clean apart)
  intro r ok u z hz x other
  have mem : z ∈ support (r.cfg.simulateAfter e r.cyclic base u
      (r.cfg.visible w r.data.nonce r.data.digest)) := by rw [ok.2]; exact hz
  have eff := r.cfg.sim_ok e r.cyclic w r.data.nonce r.data.digest base u gen ok.1 mem
  exact Correct.outside _ _ _ _ _ eff x other

include base in
theorem sequence_two (gen : Function.Surjective fun a : BLSScalar => a • base)
    (rs : List Query) (t : Cache₂)
    (valid : ∀ r ∈ rs, Eligible e w r ∧ Eligible e u r)
    (clean : ∀ r ∈ rs, Fresh r t) (apart : rs.Pairwise (Apart GT)) :
    run (real e w) (rs.map next) () t =ᵈ run (real e u) (rs.map next) () t := by
  refine freshTwo e base w u gen _ _ _ (fresh_list _ _ ?_ _ t valid clean apart)
  intro r ok t z hz x other
  have eff := (r.cfg.after_ok e r.cyclic u r.data.nonce r.data.digest t ok.2.1 hz).2
  exact Correct.outside _ _ _ _ _ eff x other

/-- An empty-start, fixed-configuration consumer gets an exact view
for a list of distinct (nonce, digest) pairs, even if the same holder
uses the same credential throughout. -/
theorem fresh_schedule (gen : Function.Surjective fun a : BLSScalar => a • base)
    (rs : List Query) (cfg : Config L N D Msg) (same : ∀ r ∈ rs, r.cfg = cfg)
    (valid : ∀ r ∈ rs, Eligible e w r)
    (keys : (rs.map fun r => (r.data.nonce,r.data.digest)).Nodup) :
    run (real e w) (rs.map next) () (fun _ => none) =ᵈ
      run (publicSim e base) (rs.map next) () (fun _ => none) := by
  refine sequence_privacy e base w gen _ _ valid (fun _ _ _ _ => rfl) ?_
  have h := List.pairwise_map.mp keys
  exact h.imp_of_mem (fun {x y} hx hy diff =>
    different_request x y ((same x hx).trans (same y hy).symm) diff)


section Repeat

local notation "Output" => Result GT L N D Msg

/-- After seeing the response and table, the observer decides whether
to repeat the request or choose a disjoint second scope. -/
def repeatOrSwitch (call : Kernel Query Cache₂ Y) (r v : Query) (t : Cache₂)
    (again : Output → Bool) : ProbComp (Output × Query × Output) := do
  let z ← call r t
  let choice := if again z then r else v
  let y ← call choice z.2
  pure (z,choice,y)

def occupied (x : Addr) (a : FieldWord) : Cache₂ :=
  Function.update (fun _ => none) x (some a)

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem occupied_size (x : Addr) (a : FieldWord) : CacheSize (occupied x a) 1 := by
  refine ⟨[x],le_rfl,?_⟩
  intro j hj
  by_cases h : j = x
  · exact List.mem_singleton.mpr h
  simp [occupied,Function.update_of_ne h] at hj

include base in
theorem repeat_bound (gen : Function.Surjective fun a : BLSScalar => a • base)
    (r v : Query) (ok : Eligible e w r ∧ Eligible e u r)
    (alt : Eligible e w v ∧ Eligible e u v) (apart : Apart GT r v)
    (x : Addr) (a : FieldWord) (hit : r.cfg.InScope r.data.nonce r.data.digest x)
    (again : Output → Bool) :
    tv (repeatOrSwitch (real e w) r v (occupied x a) again)
       (repeatOrSwitch (real e u) r v (occupied x a) again) ≤
      (blsOrder : ℝ≥0∞)⁻¹ + (3 / (blsOrder : ℝ≥0∞)) *
        Pr{let z ← real e u r (occupied x a)}[again z = true] := by
  let : MeasurableSpace Output := ⊤
  let t := occupied x a
  let event := {z | again z = true}
  let cost := event.indicator (fun _ => (3 : ℝ≥0∞) / blsOrder)
  have size := occupied_size x a
  have avg : Session.average (real e u r t) cost =
      (3 / (blsOrder : ℝ≥0∞)) * Pr{let z ← real e u r t}[again z = true] := by
    unfold Session.average cost
    rw [lintegral_indicator MeasurableSet.of_discrete,lintegral_const,Measure.restrict_apply_univ,
      prEvent_eq_evalDist_of_discrete]
  unfold repeatOrSwitch
  refine (weighted (real e w r t) (real e u r t) _ _ cost ?_).trans (add_le_add ?_ avg.le)
  · intro z hz
    dsimp only
    refine (postprocess _ _ _).trans ?_
    have eff := (r.cfg.after_ok e r.cyclic u r.data.nonce r.data.digest t ok.2.1 hz).2
    by_cases h : again z = true
    · rw [ite_eq_left h]
      have h3 : CacheSize z.2 3 := eff.2.1 1 size
      rw [show cost z = 3 / (blsOrder : ℝ≥0∞) from Set.indicator_of_mem h _]
      refine (single_two e base w u gen r z.2 ok.1 ok.2).trans ?_
      simpa only [div_eq_mul_inv,Nat.cast_ofNat] using price_size r z.2 3 h3
    · rw [ite_eq_right h]
      rw [show cost z = 0 from Set.indicator_of_notMem h _]
      refine (single_two e base w u gen v z.2 alt.1 alt.2).trans (free v z.2 ?_)
      intro j hj
      have off : ¬ r.cfg.InScope r.data.nonce r.data.digest j := fun hr => apart j hr hj
      have hx : j ≠ x := fun he => off (he.symm ▸ hit)
      exact (Correct.outside _ _ _ _ _ eff j off).trans (Function.update_of_ne hx _ _)
  · refine (single_two e base w u gen r t ok.1 ok.2).trans ?_
    simpa using price_size r t 1 size

end Repeat

end DeviceBinding.PSDate.Repeated
