-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkProbability

/-! Running the registered verifier after the wallet is equivalent, at fixed
public tables, to attaching the verified observation to the wallet result.
The equality is before interpreting the physical signing port. -/
namespace DeviceBinding.SharedShaReplay.ShakeFork
open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot

set_option maxRecDepth 3500
set_option exponentiation.threshold 1024

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

def attach {A B S : Type} (f : A → B) (r : (A × SigningLog) × S) := ((f r.1.1,r.1.2),r.2)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observedPass_fixed (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out) :
    fixedClient shaFn shake (observePublicPass (profile := profile) pg v parsed P) =
      fixedObservation (profile := profile) pg v shaFn shake parsed <$> fixedClient shaFn shake P := by
  have h := observe_fixed (profile := profile) pg v shaFn shake parsed
  simp only [observePublicPass, fixedClient, simulateQ_bind, map_eq_bind_pure_comp] at h ⊢
  exact bind_congr h

private theorem tapePass_map {K V A B : Type} (P : OracleComp (Signing.Table.Spec K V) A)
    (f : A → B) (world : Rewinding.fixedTape.World) :
    (Signing.fixedTapePass (f <$> P)).run world =
      (fun z => (f z.1,z.2)) <$> (Signing.fixedTapePass P).run world := by
  change (fun z => (z.1,z.2.1)) <$> (simulateQ Signing.fixedTapePassImpl (f <$> P)).run (world,Rewinding.fixedTape.begin) =
    (fun z => (f z.1,z.2)) <$> ((fun z => (z.1,z.2.1)) <$> (simulateQ Signing.fixedTapePassImpl P).run (world,Rewinding.fixedTape.begin))
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]

/-- A deterministic relabeling of a fixed-table physical program preserves its
private tape, logical signing log and addressed signing memo. -/
theorem mappedTapePass {A B : Type} (table : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp Client A) (R : OracleComp Client B) (f : A → B)
    (eq : fixedClient table shake R = f <$> fixedClient table shake P) (memo : ReplayMemo) :
    fixedClient table shake (tapePass R memo) = attach f <$> fixedClient table shake (tapePass P memo) := by
  have addressed (world : Rewinding.fixedTape.World) :
      addressedPass table shake R world = attach f <$> addressedPass table shake P world := by
    simp only [addressedPass, eq, simulateQ_map, StateT.run_map, tapePass_map, Functor.map_map]
    rfl
  simp only [fixed_tapePass, addressed, simulateQ_map, StateT.run_map, Functor.map_map, attach]

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observedAddressedPass (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out) (world : Rewinding.fixedTape.World) :
    addressedPass shaFn shake (observePublicPass (profile := profile) pg v parsed P) world =
      attach (fixedObservation (profile := profile) pg v shaFn shake parsed) <$> addressedPass shaFn shake P world := by
  simp only [addressedPass, observedPass_fixed, simulateQ_map, StateT.run_map, tapePass_map, Functor.map_map]
  rfl

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observedTapePass (shaFn : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out) (memo : ReplayMemo) :
    fixedClient shaFn shake (tapePass (observePublicPass (profile := profile) pg v parsed P) memo) =
      attach (fixedObservation (profile := profile) pg v shaFn shake parsed) <$> fixedClient shaFn shake (tapePass P memo) := by
  simp only [fixed_tapePass, observedAddressedPass, simulateQ_map, StateT.run_map, Functor.map_map, attach]

def attachLog {A B : Type} (f : A → B) (x : A × SigningLog) := (f x.1,x.2)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
/-- Execute the actual registered observer in both replayed passes. The
word address for the second pass is chosen from the first observed digest.
The equality preserves the original and child logs and holds with the
physical signing/coin ports still open. -/
theorem observedPhysicalPair (shaFn : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (P : OracleComp Client Out) (x : Sample) :
    let root : Out × SigningLog → BindingDigest := fun z => selectedRoot pg v shaFn parsed z.1
    let pass := observePublicPass (profile := profile) pg v parsed P
    let observed := fun words => fixedObservation (profile := profile) pg v shaFn (joinedShake outside words) parsed
    physicalPair shaFn (joinedShake outside x.1) pass (fun z =>
      (joinedShake outside (Function.update x.1 z.1.binding x.2), pass)) =
      (fun z => (attachLog (observed x.1) z.1, attachLog (observed (replayWords root x z.1)) z.2)) <$>
        physicalPair shaFn (joinedShake outside x.1) P (fun z => (joinedShake outside (replayWords root x z), P)) := by
  dsimp only
  simp only [physicalPair, observedTapePass, bind_map_left, attach, attachLog, map_bind, map_pure]
  rfl

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

noncomputable def observedExperiment (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client Out) (parsed : ParsedBindingTail pg v)
    (initialLog : SigningLog) : ProbComp (PairReport (Obs × SigningLog)) :=
  let pass := observePublicPass (profile := profile) pg v parsed P
  (simulateQ (Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ shaFn) secret)
    (do let x ← liftComp ($ᵗ Sample) Physical
        Prod.mk x <$> physicalPair shaFn (joinedShake outside x.1) pass (fun z =>
          (Function.update (joinedShake outside x.1) (ShakeProjection.address z.1.binding) x.2,pass)))).run' initialLog

noncomputable def observeReport (shaFn : ByteArray → BindingDigest) (outside : ByteArray → Prefix128)
    (parsed : ParsedBindingTail pg v) (r : PairReport (Out × SigningLog)) : PairReport (Obs × SigningLog) :=
  let f := fun words => fixedObservation (profile := profile) pg v shaFn (joinedShake outside words) parsed
  let root := fun z : Out × SigningLog => selectedRoot pg v shaFn parsed z.1
  (r.1,attachLog (f r.1.1) r.2.1,attachLog (f (replayWords root r.1 r.2.1)) r.2.2)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observedExperiment_eq (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client Out) (parsed : ParsedBindingTail pg v)
    (initialLog : SigningLog) :
    observedExperiment (profile := profile) pg v secret shaFn outside P parsed initialLog =
      observeReport (profile := profile) pg v shaFn outside parsed <$>
        signedPairExperiment secret shaFn outside P (fun z => selectedRoot pg v shaFn parsed z.1) initialLog := by
  simp only [observedExperiment, signedPairExperiment, ← joinedShake_update, observedPhysicalPair,
    simulateQ_bind, simulateQ_map, StateT.run'_eq, StateT.run_bind, StateT.run_map, map_bind,
    Functor.map_map, observeReport]

/-- The probability inequality with the actual observer executed inside both
passes, using the original raw SHAKE byte address and both runs' signing logs. -/
theorem observedPair_acceptance (secret : P256Scalar) (shaFn : ByteArray → BindingDigest)
    (outside : ByteArray → Prefix128) (P : OracleComp Client Out) (q : Nat)
    (budget : IsQueryBoundP P asksShake q) (initialLog : SigningLog)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (parsed : ParsedBindingTail pg v) :
    let run := observedExperiment (profile := profile) pg v secret shaFn outside P parsed initialLog
    let score := fun (_ : DigestWords) => registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let root := fun z : Obs × SigningLog => z.1.binding
    let e := (Pr{let z ← run}[firstGood score z = true]).toReal
    let p := (Pr{let z ← run}[changedGood root score z = true]).toReal
    e ^ 2 ≤ ((q+1 : Nat) : ℝ) * (p + e / (2 ^ 128 : Nat)) := by
  dsimp only
  rw [observedExperiment_eq]
  simp only [prEvent_map]
  exact signedPair_acceptance (profile := profile) pg v secret shaFn outside P q budget initialLog
    GT HT valid k schemaWidth nonce parsed

end DeviceBinding.SharedShaReplay.ShakeFork
