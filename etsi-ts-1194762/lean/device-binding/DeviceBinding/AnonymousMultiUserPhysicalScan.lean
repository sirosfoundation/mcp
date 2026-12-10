-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousMultiUserSigning
import DeviceBinding.AnonymousPhysicalForgery

/-! # Scoring the physical public scan in the multi-user ECDSA experiment -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay Socket CanonicalFourSlot
open SharedShaReplay.AuxiliaryCommon

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

variable {honest L limbs coreCount : Nat} {G1 Tom Out : Type}
variable {cfg : TransferConfig} {profile : Profile}
variable [AddCommGroup G1] [Module BLSScalar G1] {I : Issuer BLSScalar G1 L}
variable (pg : PedGens G1) (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (valid : cfg.Valid)

/-- Public reduction input resulting from a single physical execution: the
retained acceptance and two native observations. -/
structure PhysicalPair (G1 Out : Type) (L limbs reps : Nat) where
  accepted : RetainedAcceptance G1 L limbs
  original : InnerDigestNative.Observation Out limbs reps
  sibling : InnerDigestNative.Observation Out limbs reps

local notation "Pair" => PhysicalPair G1 Out L limbs cfg.reps

/-- A producer has the native public-key and byte-oracle interface. Its output
contains no auxiliary BBS sibling, enrollment secrets, or challenger history. -/
abbrev PairProducer (honest : Nat) (G1 Out : Type) (L limbs reps : Nat) :=
  (Fin honest → PublicKey) → OracleComp (Ports honest) (Option (PhysicalPair G1 Out L limbs reps))

private noncomputable def checked (pub : Fin honest → PublicKey) (pair : Pair) (logs : Logs honest)
    (digest : BindingDigest) : Option (Candidate honest) :=
  if pair.accepted.digest = digest then
    (physicalForgery (profile := profile) pg v valid pub pair.accepted pair.original pair.sibling logs).map
      fun out => ⟨out.1, pair.accepted.view.target.message, out.2⟩
  else none

private theorem checked_sound (pub : Fin honest → PublicKey) (pair : Pair) (logs : Logs honest)
    (digest : BindingDigest) (claim : Candidate honest)
    (returned : checked (profile := profile) pg v valid pub pair logs digest = some claim) :
    claim.message = pair.accepted.view.target.message ∧ Wins pub logs claim digest := by
  unfold checked at returned
  split at returned
  · rename_i matching
    cases scan : physicalForgery (profile := profile) pg v valid pub pair.accepted pair.original pair.sibling logs with
    | none => simp [scan] at returned
    | some out =>
      simp only [scan, Option.map_some, Option.some.injEq] at returned
      subst claim
      refine ⟨rfl, ?_⟩
      exact (physicalForgery_sound (profile := profile) pg v valid pub pair.accepted pair.original pair.sibling
        logs out (fun _ => InnerDigestSigning.p256Representative digest) (by rw [matching]) scan).2
  · cases returned

private noncomputable def submit (pub : Fin honest → PublicKey) (logs : Logs honest) :
    Option Pair → OracleComp (Ports honest) (Option (Candidate honest))
  | none => pure none
  | some pair => do
    let digest ← (Ports honest).query (.inr pair.accepted.view.target.message)
    pure (checked (profile := profile) pg v valid pub pair logs digest)

/-- Only the public reduction's own query/reply history is used in the scan.
The retained digest is compared with the challenger's byte-indexed SHA reply. -/
noncomputable def scanClient (produce : PairProducer honest G1 Out L limbs cfg.reps) : Client honest :=
  fun pub => do
    let (pair,copy) ← copyRun (produce pub) (fun _ => [])
    submit (profile := profile) pg v valid pub copy pair

/-- The scan adds no physical signing requests. This includes the cost of the
client-side history used to select its output. -/
theorem scanClient_signBudget (produce : PairProducer honest G1 Out L limbs cfg.reps)
    (pub : Fin honest → PublicKey) (s : Nat)
    (budget : IsQueryBoundP (produce pub) (fun q => Signing.ReplayAuxiliary.baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (scanClient (profile := profile) pg v valid produce pub)
      (fun q => Signing.ReplayAuxiliary.baseCost Sum.isRight q = true) s := by
  apply isQueryBoundP_bind (m := 0) (copyRun_budget _ _ _ s budget)
  rintro ⟨(_ | pair),logs⟩ _
  · exact isQueryBoundP_pure _ _ _
  · unfold submit
    rw [← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [Signing.ReplayAuxiliary.baseCost]))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The client makes at most one extra public SHA request to compare the
retained digest. A submitted candidate also incurs the challenger's own final read. -/
theorem scanClient_shaBudget (produce : PairProducer honest G1 Out L limbs cfg.reps)
    (pub : Fin honest → PublicKey) (h : Nat)
    (budget : IsQueryBoundP (produce pub) (fun q => q.isRight = true) h) :
    IsQueryBoundP (scanClient (profile := profile) pg v valid produce pub)
      (fun q => q.isRight = true) (h+1) := by
  apply isQueryBoundP_bind (copyRun_budget _ _ _ h budget)
  rintro ⟨(_ | pair),logs⟩ _
  · exact isQueryBoundP_pure _ _ _
  · exact isQueryBoundP_bind (m := 0) ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Direct measurement on the *same* pair and the challenger's genuine full
logs. This comparison trial does not run the producer a second time. -/
noncomputable def scanTrial (keys : Fin honest → EnrollmentSecret)
    (produce : PairProducer honest G1 Out L limbs cfg.reps) : OracleComp Raw Bool := do
  let pub := honestPublicKey ∘ keys
  let (pair,logs) ← run keys (produce pub) (fun _ => [])
  match pair with
  | none => pure false
  | some pair =>
    let digest ← raw pair.accepted.view.target.message
    pure (decide (pair.accepted.digest = digest) &&
      (physicalForgery (profile := profile) pg v valid pub pair.accepted pair.original pair.sibling logs).isSome)

private theorem checked_isSome (pub : Fin honest → PublicKey) (pair : Pair) (logs : Logs honest)
    (digest : BindingDigest) :
    (checked (profile := profile) pg v valid pub pair logs digest).isSome =
      (decide (pair.accepted.digest = digest) &&
        (physicalForgery (profile := profile) pg v valid pub pair.accepted pair.original pair.sibling logs).isSome) := by
  by_cases same : pair.accepted.digest = digest <;> simp [checked, same]

private theorem submit_run (keys : Fin honest → EnrollmentSecret) (pub : Fin honest → PublicKey)
    (logs : Logs honest) (pair : Pair) :
    run keys (submit (profile := profile) pg v valid pub logs (some pair)) logs = (do
      let digest ← raw pair.accepted.view.target.message
      pure (checked (profile := profile) pg v valid pub pair logs digest, logs)) := by
  simp only [submit, run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, simulateQ_pure, StateT.run_pure]
  change ((fun r => (r,logs)) <$> raw pair.accepted.view.target.message) >>= _ = _
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp_apply, pure_bind]

/-- At fixed SHA, each pair and its full history produce exactly the same score
in the real challenge and in the direct scan. The challenger checks the
signature and full-log novelty independently at the submitted key. -/
theorem scanTrial_fixed (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (produce : PairProducer honest G1 Out L limbs cfg.reps) :
    simulateQ (Signing.Table.fixed sha) (trial keys (scanClient (profile := profile) pg v valid produce)) =
      simulateQ (Signing.Table.fixed sha) (scanTrial (profile := profile) pg v valid keys produce) := by
  classical
  simp only [trial, scanClient, run_bind, copyRun_exact, bind_map_left, bind_assoc, scanTrial, simulateQ_bind]
  apply bind_congr
  rintro ⟨out,logs⟩
  cases out with
  | none => simp [submit, run]
  | some pair =>
    rw [submit_run]
    simp only [simulateQ_bind, raw, simulateQ_spec_query, Signing.Table.fixed, pure_bind, simulateQ_pure]
    let pub := honestPublicKey ∘ keys
    let digest := sha pair.accepted.view.target.message
    rw [← checked_isSome (profile := profile) pg v valid pub pair logs digest]
    cases obtained : checked (profile := profile) pg v valid pub pair logs digest with
    | none => rfl
    | some claim =>
      have sound := checked_sound (profile := profile) pg v valid pub pair logs digest claim obtained
      simp only [simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed, pure_bind,
        simulateQ_pure, sound.1, Option.isSome_some]
      simp [pub, digest] at sound ⊢
      exact sound.2

noncomputable def scanProgram (produce : PairProducer honest G1 Out L limbs cfg.reps) : OracleComp Raw Bool := do
  let keys ← liftComp (sampleHonestKeys honest) Raw
  scanTrial (profile := profile) pg v valid keys produce

/-- Both sides sample the same independent honest keys and run the physical
producer under the common lazy SHA table. -/
theorem scanProgram_game (produce : PairProducer honest G1 Out L limbs cfg.reps) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (scanProgram (profile := profile) pg v valid produce)
      (fun _ => none) =ᵈ game (scanClient (profile := profile) pg v valid produce) := by
  apply rawRun_eq_of_fixed
  intro sha
  simp only [scanProgram, program, simulateQ_bind]
  exact bind_congr fun keys => (scanTrial_fixed (profile := profile) pg v valid sha keys produce).symm

theorem physicalScan_probability_eq_advantage (produce : PairProducer honest G1 Out L limbs cfg.reps) :
    Pr{let won ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (scanProgram (profile := profile) pg v valid produce) (fun _ => none))}[won = true] =
      advantage (scanClient (profile := profile) pg v valid produce) :=
  (scanProgram_game (profile := profile) pg v valid produce).prEvent_eq _

end DeviceBinding.AnonymousEnrollment.MultiUser
