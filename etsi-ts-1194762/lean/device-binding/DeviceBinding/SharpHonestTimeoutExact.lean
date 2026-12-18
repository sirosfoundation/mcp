-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpHonestTimeout

/-! A visible timeout is absent on every real path. If its probability
bounds the local distance at every supported nonce, it gives the exact
one-call distance, retaining both issuer and signing coins. -/

namespace DeviceBinding.SharpDate.Privacy.Timeout
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec
open ENNReal Session Sampled
open Honest (Table Ready)
open Honest.Online (Registration)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192


section Transport

variable {A B : Type}

/-- An observable event absent on the real side witnesses tightness. -/
theorem event_exact (X Y : ProbComp A) (bad : A → Prop)
    (bound : tv X Y ≤ Pr{let z ← Y}[bad z])
    (never : Pr{let z ← X}[bad z] = 0) :
    tv X Y = Pr{let z ← Y}[bad z] := by
  let : MeasurableSpace A := ⊤
  refine le_antisymm bound ?_
  have h := measure_absDiff_apply_le_measureETVDist X Y
    (s := {z | bad z}) MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete _ bad,
    ← prEvent_eq_evalDist_of_discrete _ bad,never] at h
  simpa [tv] using h

/-- Only supported choices of a common prefix need a continuation bound. -/
theorem bind_event (draw : ProbComp A) (f g : A → ProbComp B) (bad : B → Prop)
    (bound : ∀ a ∈ support draw, tv (f a) (g a) ≤ Pr{let z ← g a}[bad z]) :
    tv (draw >>= f) (draw >>= g) ≤ Pr{let z ← draw >>= g}[bad z] := by
  let : MeasurableSpace A := ⊤
  have h := weighted draw draw f g (fun a => Pr{let z ← g a}[bad z]) bound
  rw [same,zero_add] at h
  rw [prEvent_bind_eq_lintegral_of_discrete]
  exact h

theorem map_event (X Y : ProbComp A) (test : A → Prop) (f : A → B) (bad : B → Prop)
    (bound : tv X Y ≤ Pr{let z ← Y}[test z]) (preserve : ∀ z, bad (f z) ↔ test z) :
    tv (f <$> X) (f <$> Y) ≤ Pr{let z ← f <$> Y}[bad z] := by
  rw [prEvent_map,prEvent_congr _ _ _ preserve]
  exact (Independent.distance_map f X Y).trans bound

end Transport

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i : Inputs Raw)
    (K : Kernel) (t : ℕ) [DecidableEq Address]

def LocalAt (k : BLSScalarˣ) : Prop :=
  let p := R.parameters k
  ∀ n ∈ support (s.nonce p), ∀ w, Ready p (s.range p) w k →
    tv (some <$> observed p (s.range p) n s.hash R.cyclic w k (s.prior p))
      (K t p (s.range p) n s.hash R.cyclic (s.prior p)) ≤
      Pr{let z ← K t p (s.range p) n s.hash R.cyclic (s.prior p)}[z = none]

theorem draw_bound (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (close : LocalAt s R K t k) (e : BLSScalar) :
    tv (some <$> drawAt s R i k e)
      (onDraw s K t (R.parameters k) R.cyclic e) ≤
      Pr{let z ← onDraw s K t (R.parameters k) R.cyclic e}[z = none] := by
  let p := R.parameters k
  obtain ⟨v,hv⟩ := ok
  have E := refusal_iff p (s.range p) k (R.policy p) (i.raw p) (i.point p)
    (i.holder p) v (R.setup k) hv e
  unfold drawAt onDraw
  simp only [attempt,Coin.public_test (R.parameters k) k (R.setup k) e]
  cases hs : Honest.issue p k (R.policy p) (i.raw p) (i.point p) e with
  | none =>
    rw [ite_eq_left (E.mp hs),map_pure,map_pure]
    exact (same _).trans_le zero_le
  | some a =>
    have ready := (Honest.ready_of_issue p (s.range p) k (R.policy p) (i.raw p)
      (i.point p) (i.holder p) v (R.setup k) hv e hs).2
    have H : (k : BLSScalar) + e ≠ 0 :=
      fun h => Option.some_ne_none a (hs.symm.trans (E.mpr h))
    rw [ite_eq_right H,after_eq p (s.range p) s.hash R.cyclic k (i.holder p)
      (s.nonce p) (s.prior p) a,joined,map_bind]
    refine bind_event (s.nonce p) _ _ _ (fun n hn => ?_)
    have h := map_event _ _ (fun z => z = none) (Option.map (released n))
      (fun z => z = none) (close n hn _ ready) (by intro z; simp)
    rw [Functor.map_map] at h ⊢
    exact h

theorem key_bound (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (close : LocalAt s R K t k) :
    tv ((fun z => (z.1,some z.2)) <$> coinAt s R i k)
      (atIssuer s K t (R.parameters k) R.cyclic) ≤
      Pr{let z ← atIssuer s K t (R.parameters k) R.cyclic}[z.2 = none] := by
  unfold atIssuer
  rw [coinAt_law s R i k ok,Functor.map_map,map_bind]
  refine bind_event _ _ _ _ (fun e _ => ?_)
  have h := map_event _ _ (fun z => z = none)
    (Option.map (publish s (R.parameters k))) (fun z => z = none)
    (draw_bound s R i K t k ok close e) (by intro z; simp)
  have h' := map_event _ _ (fun z => z = none) (Prod.mk e)
    (fun z => z.2 = none) h (fun _ => Iff.rfl)
  simp only [Functor.map_map] at h' ⊢
  exact h'

theorem exact_joint (ok : ∀ p, R.Installed p → good s R i p)
    (close : ∀ k, LocalAt s R K t k) :
    tv (includeReal <$> coinReal s R i) (retained s R K t) =
      Pr{let z ← retained s R K t}[z.2.2 = none] := by
  refine event_exact _ _ _ ?_ ?_
  · rw [coinReal_law,map_bind,retained]
    refine bind_event _ _ _ _ (fun k _ => ?_)
    have h := map_event _ _ (fun z : BLSScalar × Option Published => z.2 = none)
      (Prod.mk k) (fun z : Retained => z.2.2 = none)
      (key_bound s R i K t k (ok _ (R.installed k)) (close k)) (fun _ => Iff.rfl)
    rw [Functor.map_map] at h ⊢
    exact h
  · rw [prEvent_map]
    simp [includeReal]

omit [DecidableEq Address] in
theorem finish_mass :
    Pr{let z ← simulate s R K t}[z = none] =
      Pr{let z ← retained s R K t}[z.2.2 = none] := by
  rw [simulate,prEvent_map]
  apply prEvent_congr
  intro z
  simp [finish]

theorem exact_sampled (ok : ∀ p, R.Installed p → good s R i p)
    (close : ∀ k, LocalAt s R K t k) :
    tv (some <$> coinReal s R i) (simulate s R K t) =
      Pr{let z ← simulate s R K t}[z = none] := by
  refine event_exact _ _ _ ?_ ?_
  · rw [finish_mass]
    have h := (Independent.distance_map finish _ _).trans_eq (exact_joint s R i K t ok close)
    rw [Functor.map_map] at h
    exact h
  · simp

end DeviceBinding.SharpDate.Privacy.Timeout
