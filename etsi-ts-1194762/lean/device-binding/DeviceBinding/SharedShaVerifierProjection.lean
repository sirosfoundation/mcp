-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaPublicSigningGame
import DeviceBinding.SharedShaAuthenticationRepresentativeProjection

/-! # Dropping ancillary verifier checks in the original one-public-SHA experiment

The wallet, the physical randomized byte signer and both verifier implementations
use one public table. The verifier may read different addresses in different
orders, including XMD blocks already queried by the wallet or signer. A fixed
table implication suffices for an upper bound with no query or collision loss.
Freshness is scored on the same extracted message and original signing log.

This is an original-run projection. It does not simulate two different replay
tables with one immutable signer, or assert an ACL2-to-Lean correspondence.
-/

namespace DeviceBinding.SharedShaReplay.VerifierProjection
open OracleComp OracleSpec SharedShaXmd

abbrev Reads := ByteArray →ₒ BindingDigest

/-- All verifier operations here are deterministic once the public table is fixed.
    An independent SHAKE function can be a parameter of the verifier. -/
def evaluate {A : Type} (sha : ByteArray → BindingDigest) (v : OracleComp Reads A) : A :=
  simulateQ (r := Id) (fun key => pure (sha key)) v

private def publicReads {A : Type} (v : OracleComp Reads A) : OracleComp Raw A :=
  simulateQ (fun key => raw key) v

private theorem fixed_reads {A : Type} (sha : ByteArray → BindingDigest) (v : OracleComp Reads A) :
    simulateQ (Signing.Table.fixed sha) (publicReads v) = pure (evaluate sha v) := by
  induction v using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind key next ih =>
    simpa [publicReads, evaluate, raw, Signing.Table.fixed, simulateQ_bind, simulateQ_spec_query]
      using ih (sha key)

open Classical in
private noncomputable def score {Out : Type} (target : Out → Option ByteArray) (o : Out) (log : SigningLog) (ok : Bool) : Bool :=
  ok && (target o).any fun msg => decide (Signing.MessageFresh log msg)

/-- Run the actual wallet and live signing interface first. A failed message
    readback is a rejection, including when a verifier otherwise returns true. -/
noncomputable def trial {Out : Type} (secret : P256Scalar) (initial : Cache)
    (wallet : OracleComp PublicPhysical Out) (target : Out → Option ByteArray)
    (verify : Out → OracleComp Reads Bool) : ProbComp Bool :=
  Signing.Table.run (fun _ => $ᵗ BindingDigest) (do
    let (o, log) ← byteSigningProgram secret wallet []
    score target o log <$> publicReads (verify o)) initial

/-- Any pointwise implication on fixed SHA tables lifts to the probabilities
    in the two executable verifiers, with an arbitrary initially filled cache. -/
theorem fresh_acceptance_le {Out : Type} (secret : P256Scalar) (initial : Cache)
    (wallet : OracleComp PublicPhysical Out) (target : Out → Option ByteArray)
    (full socket : Out → OracleComp Reads Bool)
    (project : ∀ sha o, evaluate sha (full o) = true → evaluate sha (socket o) = true) :
    Pr{let b ← trial secret initial wallet target full}[b = true] ≤
      Pr{let b ← trial secret initial wallet target socket}[b = true] := by
  let program (v : Out → OracleComp Reads Bool) : OracleComp Raw Bool := do
    let (o, log) ← byteSigningProgram secret wallet []
    score target o log <$> publicReads (v o)
  change Pr{let b ← Signing.Table.run _ (program full) initial}[b = true] ≤
    Pr{let b ← Signing.Table.run _ (program socket) initial}[b = true]
  obtain ⟨ks, hs⟩ := Signing.Table.finiteKeys (program full)
  obtain ⟨kt, ht⟩ := Signing.Table.finiteKeys (program socket)
  let keys := ks ++ kt
  have fullLaw := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) (program full) keys 0 initial
    (outsideCover_mono _ (List.subset_append_left ks kt) hs)
  have socketLaw := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) (program socket) keys 0 initial
    (outsideCover_mono _ (List.subset_append_right ks kt) ht)
  rw [← fullLaw.prEvent_eq (· = true), ← socketLaw.prEvent_eq (· = true)]
  apply prEvent_bind_mono_of_forall_le
  intro cache
  let sha := fun k => (cache k).getD 0
  change Pr{let b ← simulateQ (Signing.Table.fixed sha) (program full)}[b = true] ≤
    Pr{let b ← simulateQ (Signing.Table.fixed sha) (program socket)}[b = true]
  simp only [program, simulateQ_bind, simulateQ_map, fixed_reads, map_pure]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨o, log⟩
  by_cases h : score target o log (evaluate sha (full o)) = true
  · obtain ⟨accepted, fresh⟩ := Bool.and_eq_true_iff.mp h
    have hs : score target o log (evaluate sha (socket o)) = true :=
      Bool.and_eq_true_iff.mpr ⟨project sha o accepted, fresh⟩
    simp [h, hs]
  · simp [Bool.eq_false_iff.mpr h]

/-- A verifier may reject before reaching the socket, or run ancillary checks
    afterwards. Either implementation order gives the one-sided bound. -/
theorem with_extra_checks_le {Out : Type} (secret : P256Scalar) (initial : Cache)
    (wallet : OracleComp PublicPhysical Out) (target : Out → Option ByteArray)
    (before socket afterCheck : Out → OracleComp Reads Bool) :
    Pr{let b ← trial secret initial wallet target (fun o => do
      if !(← before o) then return false
      if !(← socket o) then return false
      afterCheck o)}[b = true] ≤
        Pr{let b ← trial secret initial wallet target socket}[b = true] := by
  apply fresh_acceptance_le
  intro sha o
  cases hb : evaluate sha (before o) <;> cases hs : evaluate sha (socket o) <;>
    simp_all [evaluate, simulateQ_bind] <;> rfl

end DeviceBinding.SharedShaReplay.VerifierProjection
