-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkConditionedClient
import DeviceBinding.ShakeForkSigningTable

/-! A supported VCV-io eager response table is realized by one deterministic
private-coin handler on every challenge table, even when programs branch
on their coin replies. This fixes the same private environment for replay
counting without making the wallet's real coins deterministic. -/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec Rewinding SharedShaXmd Socket CanonicalFourSlot

abbrev TapeState := FixedTape.tapeSpec.QueryCache × FixedTape.Cursor

private def resolveZero {A : Type} (P : ProbComp A) : A :=
  simulateQ (r := Id) (fun _ => pure 0) P

def deterministicTape (n : Nat) (st : TapeState) : Fin (n+1) × TapeState :=
  resolveZero ((FixedTape.answer n).run st)

private theorem resolve_tape {A : Type} (P : ProbComp A) (st : TapeState) :
    resolveZero ((simulateQ FixedTape.answer P).run st) =
      (simulateQ (r := StateM TapeState) deterministicTape P).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind n next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, resolveZero] at ih ⊢
    exact ih _ _

/-- All entries of a supported eager table can be read with one common
initial private-tape state and a deterministic interpreter. This is a joint
statement over every member of the finite family, before choosing a replay. -/
theorem eagerTable_fixedEnvironment {K A : Type} [Finite K] (run : K → ProbComp A)
    (F : K → A) (hf : F ∈ support (fixedTape.eagerTable run)) :
    ∃ w : FixedTape.tapeSpec.QueryCache, ∀ k,
      ((simulateQ (r := StateM TapeState) deterministicTape (run k)).run (w, fixedTape.begin)).1 = F k := by
  obtain ⟨w, law⟩ := fixedTape.eagerTable_settled run hf
  refine ⟨w, fun k => ?_⟩
  have settled := law k
  change (fun z => (z.1, z.2.1)) <$>
    (simulateQ FixedTape.answer (run k)).run (w, fixedTape.begin) =
      (pure (F k, w) : ProbComp _) at settled
  have final := congrArg resolveZero settled
  simp only [resolveZero, simulateQ_map] at final
  rw [← resolve_tape]
  exact congrArg Prod.fst final

abbrev PassState := Signing.PassLog P256Scalar ByteArray
abbrev Replies := Nat × ByteArray → Option (Signing.Signature P256Scalar)

/-- Resolve the real addressed pass against one signing table, keeping the
wallet coins honest and the logical signing state in the result. -/
def signedCoins {A : Type} (replies : Replies) (P : OracleComp Physical A) (log : PassState) :
    ProbComp (A × PassState) :=
  simulateQ (Signing.Table.fixed replies) ((simulateQ addressPhysical P).run log)

def settledDevice (replies : Replies) : FixedPhysical (PassState × TapeState)
  | .inl n, (log, tape) =>
    let z := deterministicTape n tape
    (z.1, log, z.2)
  | .inr msg, (log, tape) =>
    let reply := replies (log.1, msg)
    (reply, Signing.advanceLog log msg reply, tape)

/-- Fuse the actual signing-log program and the settled private tape.
Signing requests use their ordinal and their original message bytes. -/
theorem settledDevice_run {A : Type} (replies : Replies) (P : OracleComp Physical A)
    (log : PassState) (tape : TapeState) :
    let z := (simulateQ (r := StateM TapeState) deterministicTape (signedCoins replies P log)).run tape
    physicalEval (settledDevice replies) P (log, tape) = (z.1.1, z.1.2, z.2) := by
  induction P using OracleComp.inductionOn generalizing log tape with
  | pure _ => rfl
  | query_bind t next ih =>
    cases t with
    | inl n =>
      dsimp only
      simp only [signedCoins, physicalEval, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        addressPhysical, StateT.run_lift, Signing.Table.fixed, simulateQ_pure]
      exact ih (deterministicTape n tape).1 log (deterministicTape n tape).2
    | inr msg =>
      dsimp only
      simp only [signedCoins, physicalEval, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
        addressPhysical]
      exact ih (replies (log.1,msg)) (Signing.advanceLog log msg (replies (log.1,msg))) tape

/-- The family from which the actual two registered passes can draw their
wallet randomness after fixing public SHA, off-address SHAKE and signing replies. -/
def signedFamily {Out : Type} (replies : Replies) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client Out) (words : DigestWords) :
    ProbComp (Out × SigningLog) :=
  (fun z : Out × PassState => (z.1,z.2.2)) <$>
    signedCoins replies (fixedClient shaFn (joinedShake outside words) P) (0,[])

theorem signedFamily_fixedEnvironment {Out : Type} (replies : Replies) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client Out)
    (F : DigestWords → Out × SigningLog)
    (hf : F ∈ support (fixedTape.eagerTable (signedFamily replies shaFn outside P))) :
    ∃ w : FixedTape.tapeSpec.QueryCache, ∀ words,
      let st : PassState × TapeState := ((0,[]),w,fixedTape.begin)
      let z := physicalEval (settledDevice replies) (fixedClient shaFn (joinedShake outside words) P) st
      (z.1, z.2.1.2) = F words := by
  obtain ⟨w, law⟩ := eagerTable_fixedEnvironment _ F hf
  refine ⟨w, fun words => ?_⟩
  have observed := law words
  simp only [signedFamily, simulateQ_map, StateT.run_map] at observed
  dsimp only
  rw [settledDevice_run]
  exact observed

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- The counting inequality holds on every output table supported by the
actual randomized-wallet program with one presampled signing table. There is
no hypothesis of a deterministic wallet or of successful replay acceptance. -/
theorem signedFamily_oneWord_count (replies : Replies) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client Out) (q : Nat)
    (budget : IsQueryBoundP P asksShake q)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (parsed : ParsedBindingTail pg v) (F : DigestWords → Out × SigningLog)
    (hf : F ∈ support (fixedTape.eagerTable (signedFamily replies shaFn outside P))) :
    let pick := fun words => selectedRoot pg v shaFn parsed (F words).1
    let acc := Finset.univ.filter fun words =>
      registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
        (fixedObservation (profile := profile) pg v shaFn (joinedShake outside words) parsed (F words).1,
          (F words).2)
    Fintype.card Prefix128 * acc.card ^ 2 ≤
      (Fintype.card DigestWords * (q+1)) * ((∑ c ∈ acc, (Counting.alternatives acc pick c).card) + acc.card) := by
  obtain ⟨w, law⟩ := signedFamily_fixedEnvironment replies shaFn outside P F hf
  let st : PassState × TapeState := ((0,[]),w,fixedTape.begin)
  have family : (fun words =>
      let z := physicalEval (settledDevice replies) (fixedClient shaFn (joinedShake outside words) P) st
      (z.1,z.2.1.2)) = F := funext law
  rw [← family]
  exact fullClient_oneWord_count (profile := profile) pg v (settledDevice replies) st
    (fun z => z.1.2) shaFn outside GT HT valid k schemaWidth nonce parsed P q budget

end DeviceBinding.SharedShaReplay.ShakeFork
