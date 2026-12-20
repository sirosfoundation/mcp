-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkRegisteredCounting

/-! The finite digest-table replay applies to a client with every public
primitive and signing enabled. This module gives the explicit conditional
program. The handler retains the state of the conditioned signer and tapes. -/
namespace DeviceBinding.SharedShaReplay.ShakeFork

open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot

/-- Count a caller's SHAKE queries, including arbitrary byte prequeries. -/
def asksShake : Client.Domain → Prop
  | .inr (.inr _) => True
  | _ => False

instance (t : Client.Domain) : Decidable (asksShake t) := by
  rcases t with p | (x | k) <;> simp only [asksShake] <;> infer_instance

abbrev FixedPhysical (S : Type) := (t : Physical.Domain) → S → Physical.Range t × S

/-- After conditioning, only canonical SM-bit addresses need a finite random
table. All other SHAKE calls retain their byte-indexed answers. Both raw SHA
and XMD consult the same SHA function, and a physical call updates its state. -/
def conditionedStep {S : Type} (device : FixedPhysical S) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) : QueryImpl Client (StateT S (OracleComp DigestShake))
  | .inl t => fun st => pure (device t st)
  | .inr (.inl (.inl key)) => pure (shaFn key)
  | .inr (.inl (.inr (dst, msg))) => pure (bbsScalarView (toFieldWord (fixedExpand shaFn msg dst)))
  | .inr (.inr key) => match ShakeProjection.readAddress key with
    | none => pure (outside key)
    | some d => StateT.lift (liftM (DigestShake.query d))

def conditioned {S A : Type} (device : FixedPhysical S) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client A) (st : S) : OracleComp DigestShake (A × S) :=
  (simulateQ (conditionedStep device shaFn outside) P).run st

def physicalEval {S A : Type} (device : FixedPhysical S) (P : OracleComp Physical A) (st : S) : A × S :=
  (simulateQ (r := StateM S) (fun t => fun s => device t s) P).run st

/-- Equality of the actual fixed-client execution and the finite digest-table
execution, including returned device/tape state, for every raw client. -/
theorem conditioned_fixedRun {S A : Type} (device : FixedPhysical S) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client A) (st : S) (words : DigestWords) :
    fixedRun (conditioned device shaFn outside P st) words =
      physicalEval device (fixedClient shaFn (joinedShake outside words) P) st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [conditioned, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, fixedRun,
      fixedClient, physicalEval] at ih ⊢
    rcases t with p | ((k | ⟨dst, msg⟩) | k)
    · have step : (conditionedStep device shaFn outside (.inl p)).run st =
          pure (device p st) := rfl
      simp only [step, fixedClientImpl, simulateQ_pure, simulateQ_spec_query]
      exact ih (device p st).1 (device p st).2
    · simpa [conditionedStep, fixedClientImpl, simulateQ_bind, StateT.run_bind] using ih (shaFn k) st
    · simpa [conditionedStep, fixedClientImpl, simulateQ_bind, StateT.run_bind] using
        ih (bbsScalarView (toFieldWord (fixedExpand shaFn msg dst))) st
    · cases h : ShakeProjection.readAddress k with
      | none => simpa [conditionedStep, h, joinedShake, fixedClientImpl, simulateQ_bind, StateT.run_bind] using ih (outside k) st
      | some d => simpa [conditionedStep, h, joinedShake, fixedClientImpl, StateT.run_lift, map_bind, Function.comp_apply,
          simulateQ_bind, simulateQ_spec_query, StateT.run_bind] using ih (words d) st

theorem conditioned_budget {S A : Type} (device : FixedPhysical S) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client A) (st : S) (q : Nat)
    (hq : IsQueryBoundP P asksShake q) :
    IsQueryBoundP (conditioned device shaFn outside P st) (fun _ => True) q := by
  rw [isQueryBoundP_iff_isChargeBound] at hq ⊢
  apply hq.run_liftM
  intro t start
  rcases t with p | ((k | ⟨dst, msg⟩) | k)
  · exact PFunctor.FreeM.isChargeBound_pure _
  · exact PFunctor.FreeM.isChargeBound_pure _
  · exact PFunctor.FreeM.isChargeBound_pure _
  · cases h : ShakeProjection.readAddress k with
    | none =>
      simp only [conditionedStep, h, StateT.run_pure]
      exact PFunctor.FreeM.isChargeBound_pure _
    | some d =>
      simp only [conditionedStep, h, StateT.run_lift]
      apply PFunctor.FreeM.IsChargeBound.bind (B₂ := 0)
      · rw [OracleComp.liftM_def, PFunctor.FreeM.isChargeBound_liftObj_iff]
        decide
      · intro w
        exact PFunctor.FreeM.isChargeBound_pure _

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Count actual registered accepting pairs on a fixed stateful environment.
The physical state that supplies coins, signer replies and the log is reset
to the same initial value for each table. Relating this conditional law to
the distribution of the physical two-pass experiment is a separate step. -/
theorem fullClient_oneWord_count {S : Type} (device : FixedPhysical S) (st : S) (log : S → SigningLog)
    (shaFn : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out)
    (q : Nat) (budget : IsQueryBoundP P asksShake q) :
    let run := fun words => physicalEval device (fixedClient shaFn (joinedShake outside words) P) st
    let pick := fun words => selectedRoot pg v shaFn parsed (run words).1
    let acc := Finset.univ.filter fun words =>
      registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
        (fixedObservation (profile := profile) pg v shaFn (joinedShake outside words) parsed (run words).1,
          log (run words).2)
    Fintype.card Prefix128 * acc.card ^ 2 ≤
      (Fintype.card DigestWords * (q+1)) * ((∑ c ∈ acc, (Counting.alternatives acc pick c).card) + acc.card) := by
  let logged := (fun z : Out × S => (z.1, log z.2)) <$> conditioned device shaFn outside P st
  have withinBudget : IsQueryBoundP logged (fun _ => True) q :=
    (isQueryBoundP_map_iff ..).mpr (conditioned_budget device shaFn outside P st q budget)
  have project (words : DigestWords) : fixedRun logged words =
      ((physicalEval device (fixedClient shaFn (joinedShake outside words) P) st).1,
       log (physicalEval device (fixedClient shaFn (joinedShake outside words) P) st).2) := by
    have eq := conditioned_fixedRun device shaFn outside P st words
    simp only [logged, fixedRun, simulateQ_map]
    exact congrArg (fun z : Out × S => (z.1, log z.2)) eq
  simpa only [scoreTables, project] using registeredScore_oneWord_count (profile := profile)
    pg v shaFn outside GT HT valid k schemaWidth nonce parsed logged q withinBudget

end DeviceBinding.SharedShaReplay.ShakeFork
