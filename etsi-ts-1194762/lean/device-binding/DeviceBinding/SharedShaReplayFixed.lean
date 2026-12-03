-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayCallbacks
import DeviceBinding.SharedShaReplaySigner

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Resolve public observations from one fixed SHA function, while keeping
physical signing requests and private random calls in the client. -/
def fixedClientImpl (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    QueryImpl Client (OracleComp Physical)
  | .inl t => Physical.query t
  | .inr (.inl (.inl key)) => pure (shaFn key)
  | .inr (.inl (.inr (dst, text))) => pure (bbsScalarView (toFieldWord (fixedExpand shaFn text dst)))
  | .inr (.inr key) => pure (shake key)

def fixedClient {Out : Type} (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) : OracleComp Physical Out :=
  simulateQ (fixedClientImpl shaFn shake) P

theorem lowerRaw_bind {A B : Type} (P : OracleComp Marked A) (next : A → OracleComp Marked B) :
    lowerRaw (P >>= next) = (lowerRaw P >>= fun a => lowerRaw (next a)) := by
  simp only [lowerRaw, simulateQ_bind]

private theorem fixedQuery (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (t : Client.Domain) (log : SigningLog) :
    simulateQ (Signing.Table.fixed shaFn) (lowerRaw (compileMarked secret shake (Client.query t) log)) =
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ shaFn) secret) (fixedClientImpl shaFn shake t)).run log := by
  rcases t with t | ((key | ⟨dst, text⟩) | key)
  · have hc : compileMarked secret shake (Client.query (.inl t)) log =
        Signing.ReplayAuxiliary.embed (Aux := ScalarPort)
          ((Signing.DigestReplay.impl p256XModOrder p256Generator InnerDigestSigning.p256Representative secret t).run log) := by
      rw [compileMarked, simulateQ_spec_query]
      rfl
    rw [hc, lowerRaw_embed]
    have hf := Signing.DigestReplay.fixedImpl p256XModOrder p256Generator
      InnerDigestSigning.p256Representative secret shaFn (Physical.query t) log
    simpa only [simulateQ_spec_query, fixedClientImpl] using hf
  · change simulateQ (Signing.Table.fixed shaFn) (lowerRaw (compileMarked secret shake (sha key) log)) = _
    simp only [compile_sha, lowerRaw, simulateQ_map, simulateQ_spec_query, Signing.Table.fixed,
      fixedClientImpl, simulateQ_pure, StateT.run_pure, map_pure]
  · change simulateQ (Signing.Table.fixed shaFn) (lowerRaw (compileMarked secret shake (scalar (dst, text)) log)) = _
    simp only [compile_scalar, lowerRaw, simulateQ_map, simulateQ_spec_query, nativeExpand_fixed,
      fixedClientImpl, simulateQ_pure, StateT.run_pure, map_pure]
  · rfl

/-- Fixing the one raw SHA table preserves the outcome and chronological
physical log of the adaptive client. XMD replies are recomputed from that
same SHA function and can influence every subsequent physical request. -/
theorem compileFixed {Out : Type} (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp Client Out) (log : SigningLog) :
    simulateQ (Signing.Table.fixed shaFn) (lowerRaw (compileMarked secret shake P log)) =
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ shaFn) secret) (fixedClient shaFn shake P)).run log := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [compileMarked_bind, lowerRaw_bind, fixedClient, simulateQ_bind,
      StateT.run_bind, simulateQ_spec_query, fixedQuery]
    exact bind_congr fun z => ih z.1 z.2

def physicalSignCost : Client.Domain → Bool
  | .inl (.inr _) => true
  | _ => false

private theorem derivation_signFree (call : DerivationCall) :
    IsQueryBoundP (derivation call) (fun t => physicalSignCost t = true) 0 := by
  cases call with
  | sha256 key =>
    rw [derivation, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
  | shake128 key =>
    rw [derivation, isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
  | xmd text dst =>
    unfold derivation
    apply isQueryBoundP_simulateQ_zero
    intro t
    cases t <;> exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)

/-- Neither byte framing nor expanding derivation calls adds a physical
signature. The native source signing cap therefore applies to its raw client. -/
theorem source_signBudget {limbs reps : Nat} {Out : Type} (P : OracleComp (InnerDigestNative.Source limbs reps) Out)
    (q : Nat) (h : IsQueryBoundP P (fun t => InnerDigestNative.sourceCost .signing t = true) q) :
    IsQueryBoundP (source P) (fun t => physicalSignCost t = true) q := by
  refine h.simulateQ_of_step (impl := sourceImpl) ?_ ?_
  · intro t ht
    rcases t with (((n | msg) | ⟨digest, tail⟩) | msg) | (key | ⟨digest, addr⟩) <;>
      simp [InnerDigestNative.sourceCost] at ht
    exact (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)
  · intro t ht
    rcases t with (((n | msg) | ⟨digest, tail⟩) | msg) | (key | ⟨digest, addr⟩)
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
    · exact (ht rfl).elim
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hc => by cases hc)
    · exact derivation_signFree _

/-- Resolving public challenge observations changes no physical signing cap,
including for continuation branches selected by SHA or XMD replies. -/
theorem fixedClient_signBudget {Out : Type} (shaFn : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp Client Out) (q : Nat)
    (h : IsQueryBoundP P (fun t => physicalSignCost t = true) q) :
    IsQueryBoundP (fixedClient shaFn shake P) (fun t => t.isRight = true) q := by
  refine h.simulateQ_of_step (impl := fixedClientImpl shaFn shake) ?_ ?_
  · intro t ht
    rcases t with (n | msg) | ((key | ⟨dst, text⟩) | key) <;> simp [physicalSignCost] at ht
    exact (isQueryBoundP_query_iff _ _ _).2 (fun _ => Nat.one_pos)
  · intro t ht
    rcases t with (n | msg) | ((key | ⟨dst, text⟩) | key)
    · exact (isQueryBoundP_query_iff _ _ _).2 (fun hcoin => by cases hcoin)
    · exact (ht rfl).elim
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _
    · exact isQueryBoundP_pure _ _ _

/-- A physical signing call is covered by the agreement only at its original
message bytes. Private coin requests have no digest. -/
def signingDisagreement (left right : ByteArray → BindingDigest) : Physical.Domain → Bool
  | .inl _ => false
  | .inr msg => decide (left msg ≠ right msg)

/-- Changing the virtual SHA function is invisible to the physical ECDSA
challenger when no possible call of the resolved physical program signs at a
disagreeing message. This statement preserves every returned signature and
both the old and newly appended log entries. -/
theorem signing_agrees {Out : Type} (secret : P256Scalar) (left right : ByteArray → BindingDigest)
    (P : OracleComp Physical Out) (log : SigningLog)
    (h : IsQueryBoundP P (fun t => signingDisagreement left right t = true) 0) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator
      (InnerDigestSigning.p256Representative ∘ left) secret) P).run log =
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator
      (InnerDigestSigning.p256Representative ∘ right) secret) P).run log := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => simp only [simulateQ_pure, StateT.run_pure]
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hstep : (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ left) secret t).run log =
        (Signing.signingImpl p256XModOrder p256Generator
          (InnerDigestSigning.p256Representative ∘ right) secret t).run log := by
      cases t with
      | inl _ => rfl
      | inr msg =>
        have he : left msg = right msg := by
          by_contra hn
          exact (Nat.not_lt_zero 0) (h.1.resolve_left (by simp [signingDisagreement, hn]))
        simp only [Signing.signingRequest_run, Function.comp_apply, he]
    rw [hstep]
    refine bind_congr fun z => ih z.1 z.2 ?_
    simpa [Nat.zero_sub] using h.2 z.1

/-- An external immutable signer may replace the virtual signer under the
explicit agreement condition. The virtual public SHA and XMD responses
remain those of the virtual fork. -/
theorem compileFixed_immutableSigner {Out : Type} (secret : P256Scalar)
    (virtual physical : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) (log : SigningLog)
    (h : IsQueryBoundP (fixedClient virtual shake P)
      (fun t => signingDisagreement virtual physical t = true) 0) :
    simulateQ (Signing.Table.fixed virtual) (lowerRaw (compileMarked secret shake P log)) =
      (simulateQ (Signing.signingImpl p256XModOrder p256Generator
        (InnerDigestSigning.p256Representative ∘ physical) secret) (fixedClient virtual shake P)).run log := by
  rw [compileFixed]
  exact signing_agrees secret virtual physical _ log h

def ReplayClient.fixed (client : ReplayClient) (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    Signing.LateReplayClient P256Scalar P256Point ByteArray where
  State := client.State
  original Q := fixedClient shaFn shake (client.original Q)
  replays Q state := fixedClient shaFn shake (client.replays Q state)

/-- The coherent replay experiment is exactly the existing chronological
signing game under a fixed SHA function. The final candidate is scored with
its actual digest, including a candidate reached only after replay. -/
theorem lateProgram_fixed (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) :
    simulateQ (Signing.Table.fixed shaFn) (lateProgram secret shake client fallback) =
      (fun r => (r, shaFn (Signing.lateSignatureOutput fallback r.target r.signature).1)) <$>
        Signing.lateReplayRun p256XModOrder p256Generator
          (InnerDigestSigning.p256Representative ∘ shaFn) secret (client.fixed shaFn shake) := by
  simp only [lateProgram, Signing.lateReplayRun, ReplayClient.fixed,
    simulateQ_bind, compileFixed, map_bind, map_pure]
  apply bind_congr
  rintro ⟨⟨target, state⟩, originalLog⟩
  apply bind_congr
  rintro ⟨signature, allLog⟩
  simp only [raw, simulateQ_spec_query, Signing.Table.fixed, pure_bind, simulateQ_pure]

/-- A finite presample of the physical raw addresses fixes the whole experiment
in one draw, including all addresses reached only via XMD, recovery or a
physical signature. The initial raw table may already contain public reads. -/
theorem lateProgram_lazy_fixed (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (initial : Cache) :
    ∃ keys : List ByteArray,
      Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake client fallback) initial =ᵈ
        (Signing.Table.prefill (fun _ => $ᵗ BindingDigest) keys initial >>= fun cache =>
          let shaFn := fun key => (cache key).getD 0
          (fun r => (r, shaFn (Signing.lateSignatureOutput fallback r.target r.signature).1)) <$>
            Signing.lateReplayRun p256XModOrder p256Generator
              (InnerDigestSigning.p256Representative ∘ shaFn) secret (client.fixed shaFn shake)) := by
  obtain ⟨keys, hkeys⟩ := Signing.Table.finiteKeys (lateProgram secret shake client fallback)
  refine ⟨keys, ?_⟩
  simpa only [lateProgram_fixed] using (Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest)
    (lateProgram secret shake client fallback) keys 0 initial hkeys).symm

end DeviceBinding.SharedShaReplay
