-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningTable

/-! # A fixed reply table for a live randomized signer

The caller addresses signing requests by their ordinal within a prover run and
by message. On a first visit the adapter calls the external signing oracle and
remembers the result. The distributional statement applies to the complete
adaptive schedule, including schedules with an infinite type of possible messages.
-/

namespace DeviceBinding.Signing.Table
open OracleComp OracleSpec

variable {F Msg O Point : Type} [DecidableEq Msg]

abbrev ReplySpec (F Msg : Type) := Spec (Nat × Msg) (Option (Signature F))

/-- Relay a first request to the external signer and remember both successes and refusal. -/
def forward : QueryImpl (ReplySpec F Msg) (StateT (SigningCache F Msg) (OracleComp (SigningSpec F Msg))) :=
  fun t => match t with
    | .inl n => StateT.lift ((SigningSpec F Msg).query (.inl n))
    | .inr key => fun c => match c key with
      | some v => pure (v,c)
      | none => (fun v => (v,Function.update c key (some v))) <$> (SigningSpec F Msg).query (.inr key.2)

private theorem forward_coin (n : Nat) (c : SigningCache F Msg) : (forward (.inl n)).run c =
    (fun v => (v,c)) <$> ((SigningSpec F Msg).query (.inl n) : OracleComp (SigningSpec F Msg) _) := by
  simp [forward, StateT.run_lift]

private theorem forward_hit (k : Nat × Msg) (c : SigningCache F Msg) (v : Option (Signature F))
    (h : c k = some v) : (forward (.inr k)).run c = pure (v,c) := by
  change (match c k with | some u => pure (u,c) | none => _) = _
  rw [h]

private theorem forward_miss (k : Nat × Msg) (c : SigningCache F Msg) (h : c k = none) :
    (forward (.inr k)).run c = (fun v => (v,Function.update c k (some v))) <$>
      ((SigningSpec F Msg).query (.inr k.2) : OracleComp (SigningSpec F Msg) _) := by
  change (match c k with | some u => pure (u,c) | none => _) = _
  rw [h]
  rfl

variable [Field F] [AddCommGroup Point] [Module F Point] [Fintype F]
variable (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)

/-- Run with the external signing log held by the device. -/
noncomputable def live (P : OracleComp (ReplySpec F Msg) O) (c : SigningCache F Msg)
    (log : Log F Msg) := (simulateQ (signingImpl xModOrder G hash d) ((simulateQ forward P).run c)).run log

noncomputable def drawAt (key : Nat × Msg) : ProbComp (Option (Signature F)) :=
  randomizedSign xModOrder G d (hash key.2)

/-- Projecting the caller's result gives exactly the program run with independent
randomized signing replies on cache misses. External signing queries retain their full log. -/
theorem live_output (P : OracleComp (ReplySpec F Msg) O) (c : SigningCache F Msg) (log : Log F Msg) :
    (fun z => z.1.1) <$> live xModOrder G hash d P c log = run (drawAt xModOrder G hash d) P c := by
  induction P using OracleComp.inductionOn generalizing c log with
  | pure o => simp [live, run]
  | query_bind t next ih =>
    simp only [live, run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    cases t with
    | inl n =>
      simp only [forward_coin, simulateQ_map, StateT.run_map, simulateQ_spec_query, signingCoins_run,
        Functor.map_map, bind_map_left]
      change _ = _ >>= fun v => _
      simp only [impl, StateT.run_lift]
      exact bind_congr fun v => ih v c log
    | inr k =>
      cases h : c k with
      | some v =>
        simp only [forward_hit _ _ _ h, simulateQ_pure, StateT.run_pure, pure_bind]
        simpa [impl, StateT.run, h] using ih v c log
      | none =>
        simp only [forward_miss _ _ h, simulateQ_map, StateT.run_map, simulateQ_spec_query,
          bind_map_left]
        change _ = _ >>= fun z => _
        simp only [impl, StateT.run, h, bind_map_left]
        have hs : signingImpl xModOrder G hash d (.inr k.2) log = _ :=
          signingRequest_run xModOrder G hash d k.2 log
        rw [hs, bind_map_left]
        apply bind_congr
        intro v
        exact ih v (Function.update c k (some v)) _

/-- For every complete finite-branching signing schedule there is a finite presampling
of independent replies that gives the same output law as one live honest signer. -/
theorem live_fixedTable (P : OracleComp (ReplySpec F Msg) O) (log : Log F Msg) :
    ∃ keys : List (Nat × Msg),
      (prefill (drawAt xModOrder G hash d) keys (fun _ => none) >>= fun c =>
        simulateQ (fixed (fun k => (c k).getD none)) P) =ᵈ
      ((fun z => z.1.1) <$> live xModOrder G hash d P (fun _ => none) log) := by
  obtain ⟨keys,hkeys⟩ := finiteKeys P
  refine ⟨keys,?_⟩
  rw [live_output]
  exact fixedTable _ P keys none hkeys

end DeviceBinding.Signing.Table
