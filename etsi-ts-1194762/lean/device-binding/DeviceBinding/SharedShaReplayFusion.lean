-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayAgreement
import DeviceBinding.SharedShaReplayNative

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private noncomputable def byteSigningImpl (secret : P256Scalar) :
    QueryImpl PublicPhysical (StateT SigningLog (OracleComp Raw))
  | .inl t => Signing.DigestReplay.impl p256XModOrder p256Generator InnerDigestSigning.p256Representative secret t
  | .inr key => StateT.lift (raw key)

/-- Close the physical signer through the actual signed-message digest
handler and retain the complete chronological byte-message log. -/
noncomputable def byteSigningProgram {A : Type} (secret : P256Scalar)
    (P : OracleComp PublicPhysical A) (log : SigningLog) : OracleComp Raw (A × SigningLog) :=
  (simulateQ (byteSigningImpl secret) P).run log

private theorem byteProgram_bind {A B : Type} (secret : P256Scalar) (P : OracleComp PublicPhysical A)
    (next : A → OracleComp PublicPhysical B) (log : SigningLog) : byteSigningProgram secret (P >>= next) log =
      byteSigningProgram secret P log >>= fun z => byteSigningProgram secret (next z.1) z.2 := by
  simp only [byteSigningProgram, simulateQ_bind, StateT.run_bind]

private def rawPhysicalLift : QueryImpl Raw (OracleComp PublicPhysical)
  | .inl n => PublicPhysical.query (.inl (.inl n))
  | .inr key => PublicPhysical.query (.inr key)

private theorem byteProgram_public {A : Type} (secret : P256Scalar) (P : OracleComp Raw A) (log : SigningLog) :
    byteSigningProgram secret (simulateQ rawPhysicalLift P) log = (fun a => (a, log)) <$> P := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => simp [byteSigningProgram]
  | query_bind t next ih =>
    rw [simulateQ_bind, byteProgram_bind, simulateQ_spec_query]
    have h : byteSigningProgram secret (rawPhysicalLift t) log =
        (fun a => (a, log)) <$> (Raw.query t : OracleComp Raw _) := by
      cases t <;> simp [byteSigningProgram, rawPhysicalLift, byteSigningImpl, Signing.DigestReplay.impl, raw]
    rw [h, bind_map_left, map_bind]
    exact bind_congr fun a => ih a log

private theorem byteProgram_lower_step (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (t : Client.Domain) (log : SigningLog) :
    byteSigningProgram secret (lowerExternal shake (Client.query t)) log =
      lowerRaw (compileMarked secret shake (Client.query t) log) := by
  rcases t with (n | msg) | ((key | ⟨dst, text⟩) | key)
  · rfl
  · change byteSigningProgram secret (PublicPhysical.query (.inl (.inr msg))) log =
      lowerRaw (compileMarked secret shake (sign msg) log)
    rw [compile_sign]
    change _ = lowerRaw (Signing.ReplayAuxiliary.embed (Aux := ScalarPort) (do
      let digest ← raw msg
      let reply ← liftComp (Signing.randomizedSign p256XModOrder p256Generator secret
        (InnerDigestSigning.p256Representative digest)) Raw
      pure (reply, (Signing.advanceLog (0, log) msg reply).2)))
    rw [lowerRaw_embed]
    simp only [byteSigningProgram, simulateQ_spec_query, byteSigningImpl, Signing.DigestReplay.impl, StateT.run]
    rfl
  · change byteSigningProgram secret (PublicPhysical.query (.inr key)) log =
      lowerRaw (compileMarked secret shake (sha key) log)
    rw [lower_sha]
    simp [byteSigningProgram, byteSigningImpl, raw]
  · change byteSigningProgram secret (bbsScalarView <$> simulateQ rawPhysicalLift (nativeExpand text dst)) log =
      lowerRaw (compileMarked secret shake (scalar (dst, text)) log)
    rw [byteSigningProgram, simulateQ_map, StateT.run_map, ← byteSigningProgram, byteProgram_public, compile_scalar]
    simp [lowerRaw, Functor.map_map]
  · rfl

theorem byteSigningProgram_lowerExternal {A : Type} (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (log : SigningLog) :
    byteSigningProgram secret (lowerExternal shake P) log = lowerRaw (compileMarked secret shake P log) := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure _ => rfl
  | query_bind t next ih =>
    have h : lowerExternal shake (Client.query t >>= next) =
        lowerExternal shake (Client.query t) >>= fun a => lowerExternal shake (next a) := by
      simp only [lowerExternal, simulateQ_bind]
    rw [h, byteProgram_bind, compileMarked_bind, lowerRaw_bind, byteProgram_lower_step]
    exact bind_congr fun z => ih z.1 z.2

private theorem byteProgram_query {A : Type} (secret : P256Scalar) (t : PublicPhysical.Domain)
    (next : PublicPhysical.Range t → OracleComp PublicPhysical A) (log : SigningLog) :
    byteSigningProgram secret (PublicPhysical.query t >>= next) log =
      (byteSigningImpl secret t).run log >>= fun z => byteSigningProgram secret (next z.1) z.2 := by
  simp only [byteSigningProgram, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]

private theorem target_coin {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (n : Nat) (next : Fin (n + 1) → OracleComp Raw A) (table : Cache) :
    simulateQ (Signing.Table.fixed targets) (targetClient classify (Raw.query (.inl n) >>= next) table) =
      ((unifSpec.query n : ProbComp _) >>= fun a =>
        simulateQ (Signing.Table.fixed targets) (targetClient classify (next a) table)) := by
  rw [targetClient_bind]
  have h : targetClient classify (Raw.query (.inl n)) table =
      (fun a => (some a, table)) <$> (TargetPort.query (.inl n) : OracleComp TargetPort _) := rfl
  rw [h, bind_map_left, simulateQ_bind, simulateQ_spec_query]
  rfl

private theorem target_coins {A B : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (P : ProbComp A) (next : A → OracleComp Raw B) (table : Cache) :
    simulateQ (Signing.Table.fixed targets) (targetClient classify (liftComp P Raw >>= next) table) =
      (P >>= fun a => simulateQ (Signing.Table.fixed targets) (targetClient classify (next a) table)) := by
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n tail ih =>
    rw [liftComp_bind, liftComp_liftM_query, bind_assoc, bind_assoc]
    change simulateQ (Signing.Table.fixed targets) (targetClient classify
      ((Raw.query (.inl n) : OracleComp Raw _) >>= fun coin => liftComp (tail coin) Raw >>= next) table) = _
    rw [target_coin]
    exact bind_congr ih

def successfulTargetOutcome {A : Type} (z : TargetOutcome A) : Option (A × SigningLog) × Cache :=
  (z.1.1.map (fun out => (out, z.2)), z.1.2)

/-- The virtual signer interpreter evaluates exactly the previously audited
closed target compiler. Successful results retain both the exact original
output and the full chronological signing log. -/
theorem virtualTargetRun_fusion {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (secret : P256Scalar) (P : OracleComp PublicPhysical A) (table : Cache) (log : SigningLog) :
    successfulTargetOutcome <$>
      virtualTargetRun classify targets secret P table log =
    simulateQ (Signing.Table.fixed targets) (targetClient classify (byteSigningProgram secret P log) table) := by
  induction P using OracleComp.inductionOn generalizing table log with
  | pure _ => rfl
  | query_bind t next ih =>
    rw [byteProgram_query]
    rcases t with (n | msg) | key
    · change _ = simulateQ (Signing.Table.fixed targets) (targetClient classify
        (((fun a => (a, log)) <$> (Raw.query (.inl n) : OracleComp Raw _)) >>= fun z =>
          byteSigningProgram secret (next z.1) z.2) table)
      rw [bind_map_left, target_coin, virtualTargetRun_coin, map_bind]
      exact bind_congr fun a => ih a table log
    · rw [virtualTargetRun_sign, map_bind]
      simp only [byteSigningImpl, Signing.DigestReplay.impl, StateT.run, bind_assoc, pure_bind]
      rw [targetClient_bind, simulateQ_bind]
      refine bind_congr fun z => ?_
      rcases z with ⟨(_ | answer), table'⟩
      · rfl
      · rw [target_coins, map_bind]
        exact bind_congr fun reply => ih reply table' _
    · change _ = simulateQ (Signing.Table.fixed targets) (targetClient classify
        (((fun a => (a, log)) <$> raw key) >>= fun z => byteSigningProgram secret (next z.1) z.2) table)
      rw [bind_map_left, targetClient_bind, simulateQ_bind, virtualTargetRun_sha, map_bind]
      refine bind_congr fun z => ?_
      rcases z with ⟨(_ | answer), table'⟩
      · rfl
      · exact ih answer table' log

/-- Resolve the original immutable byte signer and the closed shared-SHA
target compiler to the same successful outputs, full logs, and raw caches
under the invariant along the actual signing and public SHA path. -/
theorem immutableTargetRun_compiler_agrees {A : Type} (classify : B0Classifier) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (terminal : A → Cache → SigningLog → Prop) (P : OracleComp Client A) (table : Cache) (log : SigningLog)
    (h : ReachableSignerAgreement classify targets physicalSha secret terminal (lowerExternal shake P) table log) :
    successfulTargetOutcome <$> immutableTargetRun classify targets physicalSha secret (lowerExternal shake P) table log =ᵈ
      simulateQ (Signing.Table.fixed targets) (targetClient classify (lowerRaw (compileMarked secret shake P log)) table) := by
  rw [← byteSigningProgram_lowerExternal, ← virtualTargetRun_fusion]
  exact (immutableTargetRun_agrees _ _ _ _ _ _ _ _ h).map successfulTargetOutcome

section Registered

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

/-- Compare the immutable signer directly to the audited target compiler for
the original registered byte verifier. The success event scores the exact
original observation and the actual original physical log. -/
theorem targetRegisteredOriginal_closed (GT HT : Tom) (valid : cfg.Valid) (parsed : ParsedBindingTail pg v)
    (k : I.K) (schemaWidth : Nat) (nonce : ByteArray) (targets : TargetKey → Word48)
    (physicalSha : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) (table : Cache)
    (h : ReachableSignerAgreement readAuthenticationB0 targets physicalSha secret (fun _ _ _ => True)
      (lowerExternal shake (registeredPass (profile := profile) pg v parsed P)) table []) :
    let pass := registeredPass (profile := profile) pg v parsed P
    let score := fun result => targetRegisteredScore (profile := profile) pg v GT HT valid k schemaWidth nonce result = true
    let scored := fun result : Option (InnerDigestNative.Observation Out limbs cfg.reps × SigningLog) × Cache =>
      result.1.elim false (registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce) = true
    Pr{let z ← immutableTargetRun readAuthenticationB0 targets physicalSha secret (lowerExternal shake pass) table []}[score z] =
      Pr{let z ← simulateQ (Signing.Table.fixed targets) (targetClient readAuthenticationB0
        (lowerRaw (compileMarked secret shake pass [])) table)}[scored z] := by
  dsimp only
  rw [← (immutableTargetRun_compiler_agrees _ _ _ _ _ _ _ _ _ h).prEvent_eq _]
  rw [prEvent_map]
  apply prEvent_congr
  rintro ⟨⟨(_ | obs), table⟩, log⟩ <;> rfl

end Registered

private theorem byteProgram_lateAdv (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) :
    byteSigningProgram secret (externalLateAdversary shake client fallback (secret • p256Generator)) [] = (do
      let Q := secret • p256Generator
      let ((target, state), originalLog) ← lowerRaw (compileMarked secret shake (client.original Q) [])
      let (signature, allLog) ← lowerRaw (compileMarked secret shake (client.replays Q state) originalLog)
      pure (Signing.lateSignatureOutput fallback target signature, allLog)) := by
  simp only [externalLateAdversary, byteProgram_bind, byteSigningProgram_lowerExternal]
  rfl

open Classical in
private noncomputable def strongByteScore (secret : P256Scalar) (z : TargetCandidate × SigningLog) : OracleComp Raw Bool := do
  let word ← raw z.1.1
  pure (decide (Signing.StrongWin p256XModOrder p256Generator (secret • p256Generator)
    (fun _ => InnerDigestSigning.p256Representative word) z.2 z.1.1 z.1.2))

theorem strongProgram_via_byte (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) :
    strongProgram secret shake client fallback =
      byteSigningProgram secret (externalLateAdversary shake client fallback (secret • p256Generator)) [] >>=
        strongByteScore secret := by
  simp only [strongProgram, lateProgram, byteProgram_lateAdv, strongByteScore, bind_assoc, pure_bind]

private noncomputable def targetStrongTail (targets : TargetKey → Word48) (secret : P256Scalar) :
    Option (TargetCandidate × SigningLog) × Cache → ProbComp (Option Bool × Cache)
  | (none, c) => pure (none, c)
  | (some candidate, c) => simulateQ (Signing.Table.fixed targets)
      (targetClient readAuthenticationB0 (strongByteScore secret candidate) c)

private theorem virtualScore_eq_target (targets : TargetKey → Word48) (secret : P256Scalar)
    (z : TargetOutcome TargetCandidate) :
    virtualTargetScore targets secret z =ᵈ
      (fun r => r.1.getD false) <$> targetStrongTail targets secret (successfulTargetOutcome z) := by
  classical
  rcases z with ⟨⟨(_ | ⟨msg, signature⟩), table⟩, log⟩
  · rfl
  · simp only [successfulTargetOutcome, Option.map_some, targetStrongTail, strongByteScore, targetClient_bind,
      simulateQ_bind, map_bind]
    by_cases h : signature.1 = 0
    · rw [virtualTargetScore, ite_eq_left h]
      refine (EvalDistEq.bind_const (fixedTargetSha readAuthenticationB0 targets msg table) (pure false)).symm.trans ?_
      apply EvalDistEq.bind_right
      intro reply
      rcases reply with ⟨(_ | word), next⟩
      · rfl
      · simp [targetClient, Signing.StrongWin, SignatureValid, h]
        rfl
    · rw [virtualTargetScore, ite_eq_right h]
      apply EvalDistEq.bind_right
      intro reply
      rcases reply with ⟨(_ | word), next⟩ <;> rfl

/-- The conditional immutable byte-signer trial has exactly the closed
programmed strong score. It uses the actual complete callback and the same
final accepted-message digest, with simulator refusals read as losses. -/
theorem targetStrongTrial_closed (targets : TargetKey → Word48) (physicalSha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (client : ReplayClient) (fallback : ByteArray) (table : Cache)
    (secret : P256Scalar)
    (h : ReachableSignerAgreement readAuthenticationB0 targets physicalSha secret (AlignedCandidateDigest targets physicalSha)
      (externalLateAdversary shake client fallback (secret • p256Generator)) table []) :
    targetStrongTrial targets physicalSha shake client fallback table secret =ᵈ
      (fun z => z.1.getD false) <$> simulateQ (Signing.Table.fixed targets)
        (targetClient readAuthenticationB0 (strongProgram secret shake client fallback) table) := by
  refine (targetStrongTrial_agrees targets physicalSha shake client fallback table secret h).trans ?_
  rw [strongProgram_via_byte, targetClient_bind, simulateQ_bind, ← virtualTargetRun_fusion, bind_map_left, map_bind]
  apply EvalDistEq.bind_right
  intro z
  have hr := virtualScore_eq_target targets secret z
  rcases z with ⟨⟨(_ | candidate), snapshot⟩, log⟩ <;>
    simpa only [targetStrongTail, successfulTargetOutcome, Option.map_none, Option.map_some, simulateQ_pure] using hr

end DeviceBinding.SharedShaReplay
