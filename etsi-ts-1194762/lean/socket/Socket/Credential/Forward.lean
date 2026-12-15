-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Issuance

/-! # Public forwarding, with two arbitrary response components

The challenger sees the key and successful encoded log. The forwarder
has neither. Adapted from the unforgeability proof for the BBS issuer. -/

open OracleComp OracleSpec
namespace Socket.Credential.Issuance

abbrev Send (F A B : Type) (L : ℕ) := ((Fin L → F) →ₒ Option (A × B))

variable {F A B : Type} {L : ℕ} {I : Scheme F L}

def signImpl (J : Issuance I A B) (k : I.Key) :
    QueryImpl (unifSpec + Send F A B L) (StateT (List (Fin L → F)) ProbComp) :=
  fun t => match t with
    | .inl n => StateT.lift (liftM (unifSpec.query n))
    | .inr m => match J.issue k m with
      | some sig => do
          modify (m :: ·)
          pure (some sig)
      | none => pure none

theorem signImpl_liftComp (J : Issuance I A B) (k : I.Key) {α : Type} (oa : ProbComp α)
    (s : List (Fin L → F)) :
    (simulateQ (signImpl J k) (liftComp oa (unifSpec + Send F A B L))).run s =
      (fun a => (a, s)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t f ih =>
    simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
    have hq : (simulateQ (signImpl J k) (liftComp (liftM (unifSpec.query t) : ProbComp _)
        (unifSpec + Send F A B L))).run s = (fun a => (a, s)) <$> liftM (unifSpec.query t) := by
      simp only [liftComp_query]
      change (simulateQ (signImpl J k)
        (liftM ((unifSpec + Send F A B L).query (.inl t)))).run s = _
      rw [simulateQ_spec_query]
      simp [signImpl]
    rw [hq, bind_map_left, map_bind]
    exact bind_congr fun a => ih a s

variable {H Chal Msg : Type} [DecidableEq H] [SampleableType Chal]

open Classical in
/-- Phase 1 run by a reduction against assumption a): the random oracle sampled by the
reduction, issuance forwarded to the signing oracle. -/
noncomputable def forward (enc : Msg → F) (issOK : (Fin L → Msg) → Prop) :
    QueryImpl (Phase1Spec H Chal B A Msg L)
      (StateT (Cache H Chal) (OracleComp (unifSpec + Send F A B L))) :=
  fun t => match t with
    | .inl t => fun σ => liftComp ((roImpl t).run σ) (unifSpec + Send F A B L)
    | .inr M => fun σ =>
        if issOK M then do
          let r ← liftM ((unifSpec + Send F A B L).query (.inr (enc ∘ M)))
          pure (r, σ)
        else pure (none, σ)

/-- One query of phase 1: forwarded versus the game's. -/
theorem phase1_bridge (J : Issuance I A B) (k : I.Key) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) (t : (Phase1Spec H Chal B A Msg L).Domain)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) :
    (simulateQ (signImpl J k) ((forward enc issOK t).run σ)).run
        (log.map fun M i => enc (M i)) =
      (fun z => ((z.1, z.2.1), z.2.2.map fun M i => enc (M i))) <$>
        (phase1Impl (J.offer enc issOK k) t).run (σ, log) := by
  classical
  rcases t with t | M
  · have e1 : (forward (H := H) (Chal := Chal) (Msg := Msg) (A := A) (B := B) enc issOK (.inl t)).run σ =
        liftComp ((roImpl t).run σ) (unifSpec + Send F A B L) := rfl
    have e2 : (phase1Impl (J.offer enc issOK k) (.inl t)).run (σ, log) =
        (fun vc => (vc.1, (vc.2, log))) <$> (roImpl t).run σ := by
      rw [map_eq_bind_pure_comp]
      rfl
    rw [e1, e2, signImpl_liftComp, Functor.map_map]
    rfl
  · by_cases hM : issOK M
    · cases hs : J.issue k (enc ∘ M) with
      | some sig =>
        simp [forward, phase1Impl, offer, hM, hs, StateT.run, signImpl]
        rfl
      | none =>
        simp [forward, phase1Impl, offer, hM, hs, StateT.run, signImpl]
        rfl
    · simp [forward, phase1Impl, offer, hM, StateT.run]
      rfl

/-- **Phase 1 forwarded is the game's phase 1.** -/
theorem phase1_world (J : Issuance I A B) (k : I.Key) (enc : Msg → F)
    (issOK : (Fin L → Msg) → Prop) {α : Type} (oa : OracleComp (Phase1Spec H Chal B A Msg L) α)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) :
    (simulateQ (signImpl J k) ((simulateQ (forward enc issOK) oa).run σ)).run
        (log.map fun M i => enc (M i)) =
      (fun z => ((z.1, z.2.1), z.2.2.map fun M i => enc (M i))) <$>
        (simulateQ (phase1Impl (J.offer enc issOK k)) oa).run (σ, log) := by
  induction oa using OracleComp.inductionOn generalizing σ log with
  | pure x => simp
  | query_bind t f ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rw [phase1_bridge, bind_map_left, map_bind]
    exact bind_congr fun z => ih z.1 z.2.1 z.2.2

end Socket.Credential.Issuance
