-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyRetained

/-! Transport a capped public presentation simulator to the one-call
issuer. The timeout is outside the actual presentation outcome. A
refusal still carries the unchanged cache and no nonce. The sampled
issuer and the actual signing coin can even be kept on timeout.
Only the supplied kernel depends on the cap. Its privacy, cost and
applicability to the prior table must be established separately. -/

namespace DeviceBinding.SharpDate.Privacy.Timeout
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec
open ENNReal Session Sampled
open Honest (Table Ready)
open Honest.Online (Registration)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

abbrev Kernel := ℕ → (p : Parameters) → Request → PluginNonce → Digest →
  Function.Bijective (fun z : BLSScalar => z • p.pg.Y1) → Table → ProbComp (Option Full)

abbrev Visible := BLSScalarˣ × BLSScalar × Published
abbrev Retained := BLSScalarˣ × BLSScalar × Option Published

def includeReal (z : Visible) : Retained := (z.1,z.2.1,some z.2.2)

def finish (z : Retained) : Option Visible := z.2.2.map fun a => (z.1,z.2.1,a)

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i : Inputs Raw)
    (K : Kernel) (t : ℕ) (ε : ℝ≥0∞)

section Public

variable (p : Parameters)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))

noncomputable def onDraw (e : BLSScalar) : ProbComp (Option PublicTrial) :=
  if p.issuer + e • p.issuerBase = 0 then pure (some (refusal (s.prior p)))
  else do
    let n ← s.nonce p
    Option.map (released n) <$> K t p (s.range p) n s.hash cyclic (s.prior p)

theorem refused (e : BLSScalar) (stop : p.issuer + e • p.issuerBase = 0) :
    onDraw s K t p cyclic e = pure (some (refusal (s.prior p))) := by
  rw [onDraw,ite_eq_left stop]

/-- Public inputs only. The issuer scalar, enrollment record, holder
and credential are unavailable to this simulator. -/
noncomputable def atIssuer : ProbComp (BLSScalar × Option Published) := do
  let e ← $ᵗ BLSScalar
  Prod.mk e <$> (Option.map (publish s p) <$> onDraw s K t p cyclic e)

end Public

noncomputable def retained : ProbComp Retained := do
  let k ← Honest.Online.keys
  Prod.mk k <$> atIssuer s K t (R.parameters k) R.cyclic

noncomputable def simulate : ProbComp (Option Visible) :=
  finish <$> retained s R K t

variable [DecidableEq Address]

/-- Demand the local estimate only on supported nonces at installed keys. -/
def CloseAt (k : BLSScalarˣ) : Prop :=
  let p := R.parameters k
  ∀ n ∈ support (s.nonce p), ∀ w, Ready p (s.range p) w k →
    tv (some <$> observed p (s.range p) n s.hash R.cyclic w k (s.prior p))
      (K t p (s.range p) n s.hash R.cyclic (s.prior p)) ≤ ε

theorem at_draw (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (close : CloseAt s R K t ε k) (e : BLSScalar) :
    tv (some <$> drawAt s R i k e)
      (onDraw s K t (R.parameters k) R.cyclic e) ≤ ε := by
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
    refine (weighted (s.nonce p) (s.nonce p) _ _ (fun _ => ε) ?_).trans ?_
    · intro n hn
      have h := (Independent.distance_map (Option.map (released n)) _ _).trans
        (close n hn _ ready)
      rw [Functor.map_map] at h ⊢
      exact h
    · rw [same,zero_add]
      exact average_le _ _ fun _ _ => le_rfl

theorem at_key (k : BLSScalarˣ) (ok : good s R i (R.parameters k))
    (close : CloseAt s R K t ε k) :
    tv ((fun z => (z.1,some z.2)) <$> coinAt s R i k)
      (atIssuer s K t (R.parameters k) R.cyclic) ≤ ε := by
  unfold atIssuer
  rw [coinAt_law s R i k ok,Functor.map_map,map_bind]
  refine (weighted _ _ _ _ (fun _ => ε) ?_).trans ?_
  · intro e _
    have h := (Independent.distance_map (Option.map (publish s (R.parameters k))) _ _).trans
      (at_draw s R i K t ε k ok close e)
    have h' := (Independent.distance_map (Prod.mk e) _ _).trans h
    simp only [Functor.map_map] at h' ⊢
    exact h'
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

theorem joint (ok : ∀ p, R.Installed p → good s R i p)
    (close : ∀ k, CloseAt s R K t ε k) :
    tv (includeReal <$> coinReal s R i) (retained s R K t) ≤ ε := by
  rw [coinReal_law,map_bind,retained]
  refine (weighted _ _ _ _ (fun _ => ε) ?_).trans ?_
  · intro k _
    have h := (Independent.distance_map (Prod.mk k) _ _).trans
      (at_key s R i K t ε k (ok _ (R.installed k)) (close k))
    rw [Functor.map_map] at h ⊢
    exact h
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

theorem sampled (ok : ∀ p, R.Installed p → good s R i p)
    (close : ∀ k, CloseAt s R K t ε k) :
    tv (some <$> coinReal s R i) (simulate s R K t) ≤ ε := by
  have h := (Independent.distance_map finish _ _).trans (joint s R i K t ε ok close)
  rw [Functor.map_map] at h
  exact h

end DeviceBinding.SharpDate.Privacy.Timeout
