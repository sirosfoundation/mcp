-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9RealLayoutUnforge
import Pseudonym.UniformFiber

/-! # Honest scalar plugin slots for the registered presentation -/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding.AcceptedTranscript.G2

open CanonicalFourSlot Socket Star

set_option exponentiation.threshold 1024

/-- The selected positions and their private openings in the full signed vector. -/
structure CoreOpenings (L coreCount : Nat) where
  messages : Fin L → BLSScalar
  signedIndex : Fin coreCount → Fin L
  blindings : Fin coreCount → BLSScalar

namespace CoreOpenings

variable {L coreCount k : Nat} (core : CoreOpenings L coreCount)

def opening (j : Fin coreCount) : BLSScalar × BLSScalar :=
  (core.messages (core.signedIndex j), core.blindings j)

def points (pg : PedGens BlsG1) (j : Fin coreCount) : BlsG1 :=
  (core.opening j).1 • pg.Y0 + (core.opening j).2 • pg.Y1

theorem opens (pg : PedGens BlsG1) (j : Fin coreCount) :
    Opens pg (core.points pg j) (core.opening j) := rfl

def dateStatement (pg : PedGens BlsG1) (cfg : DateRangePortConfig coreCount)
    (digest : BindingDigest) (nonce : PluginNonce) : DateRangePortStatement :=
  ⟨core.points pg cfg.position, digest, nonce⟩

def pseudonymOpenings (cfg : PolynomialPseudonymPortConfig coreCount k) : Pseudonym.Openings BLSScalar k :=
  core.opening ∘ cfg.positions

def pseudonymStatement (pg : PedGens BlsG1) (cfg : PolynomialPseudonymPortConfig coreCount k)
    (digest : BindingDigest) (nonce : PluginNonce) : PolynomialPseudonymPortStatement k :=
  ⟨core.points pg ∘ cfg.positions,
    Pseudonym.polynomialValue cfg.scopeScalar (fun i => (core.pseudonymOpenings cfg i).1) • cfg.scopePoint,
    digest, nonce⟩

theorem pseudonym_validWitness (pg : PedGens BlsG1) (cfg : PolynomialPseudonymPortConfig coreCount k)
    (digest : BindingDigest) (nonce : PluginNonce)
    (valid : (cfg.native (core.pseudonymStatement pg cfg digest nonce)).valid)
    (seeds : ∀ i, (core.pseudonymOpenings cfg i).1 ≠ 0) :
    Pseudonym.ValidWitness pg (cfg.native (core.pseudonymStatement pg cfg digest nonce))
      (core.pseudonymOpenings cfg) := by
  refine ⟨valid, seeds, Prod.ext rfl ?_⟩
  exact Pseudonym.weighted_sum_eq_polynomial _ _

end CoreOpenings

variable {Device : Type}

/-- Read the scalar reply from the same padded cache used for the four-slot verifier. -/
abbrev ScalarRun (Device A : Type) := StateT (Cache Key (FieldWord × Device)) ProbComp A

def scalarAnswer (word : FieldWord) : BLSScalar := bbsScalarView word

theorem scalarAnswer_val (word : FieldWord) : (scalarAnswer word).val = bbsScalarView word := by
  have bounded : bbsScalarView word < blsOrder :=
    Nat.mod_lt _ (by decide : 0 < bbsScalarOrder)
  exact ZMod.val_natCast_of_lt bounded

variable [SampleableType Device]

theorem scalarStep_support (key : Key) (cache : Cache Key (FieldWord × Device))
    {z : (FieldWord × Device) × Cache Key (FieldWord × Device)}
    (supported : z ∈ support ((roStep key).run cache)) :
    z.2 key = some z.1 ∧ ∀ j reply, cache j = some reply → z.2 j = some reply := by
  cases h : cache key with
  | none =>
    rw [roStep_run_fresh _ _ h, support_map] at supported
    obtain ⟨a, _, rfl⟩ := supported
    refine ⟨Function.update_self _ _ _, fun j reply hReply => ?_⟩
    have different : j ≠ key := fun eq => by simp [eq, h] at hReply
    exact (Function.update_of_ne different _ _).trans hReply
  | some a =>
    rw [Derived.roStep_run_cached _ _ h, support_pure, Set.mem_singleton_iff] at supported
    subst z
    exact ⟨h, fun _ _ h => h⟩

section Pseudonym

variable {coreCount k : Nat} (cfg : PolynomialPseudonymPortConfig coreCount k)
variable (pg : PedGens BlsG1) (s : PolynomialPseudonymPortStatement k)
variable (w mask : Pseudonym.Openings BLSScalar k)

/-- One PM attempt. Annex A.7.4.4 aborts on identity T₂ before the challenge lookup. -/
noncomputable def pseudonymFromMask : ScalarRun Device (Option (Pseudonym.Proof BLSScalar k)) := do
  let first := Pseudonym.representation pg (cfg.native s) mask
  if first.2 = 0 then return none
  let answer ← roStep (scalarKey 2 (cfg.payload s first))
  let c := scalarAnswer answer.1
  return some (c, Pseudonym.responseShift c w mask)

theorem pseudonymFromMask_identity (h : (Pseudonym.representation pg (cfg.native s) mask).2 = 0)
    (cache : Cache Key (FieldWord × Device)) :
    (pseudonymFromMask cfg pg s w mask).run cache = pure (none, cache) := by
  simp [pseudonymFromMask, h, StateT.run_pure]

omit [SampleableType Device] in
private theorem pseudonym_accepts (hw : Pseudonym.ValidWitness pg (cfg.native s) w)
    (h : (Pseudonym.representation pg (cfg.native s) mask).2 ≠ 0) (a : FieldWord × Device) :
    (cfg.fs pg).accepts s (scalarAnswer a.1, Pseudonym.responseShift (scalarAnswer a.1) w mask)
      (bbsScalarView a.1) = true := by
  rw [← scalarAnswer_val a.1, cfg.accepts]
  have first := congrArg Prod.snd
    (Pseudonym.recompute_honest pg (cfg.native s) w mask hw (scalarAnswer a.1))
  change (Pseudonym.representation pg (cfg.native s) _ - _ • (cfg.native s).target).2 = _ at first
  simp only [CompactFS.accepts, Pseudonym.fs, first, hw.1, true_and, decide_eq_true_eq,
    decide_true, Bool.and_true]
  exact h

/-- Every returned PM proof reconstructs the queried registered key and verifies with its saved reply.
    The attempt preserves all earlier cache entries, including on an identity abort. -/
theorem pseudonymFromMask_support (hw : Pseudonym.ValidWitness pg (cfg.native s) w)
    (cache : Cache Key (FieldWord × Device))
    {z : Option (Pseudonym.Proof BLSScalar k) × Cache Key (FieldWord × Device)}
    (supported : z ∈ support ((pseudonymFromMask cfg pg s w mask).run cache)) :
    (∀ proof, z.1 = some proof →
      ∃ answer, z.2 (scalarKey 2 (cfg.payload s ((cfg.fs pg).firstMsg s proof))) = some answer ∧
        (cfg.fs pg).accepts s proof (bbsScalarView answer.1) = true) ∧
    ∀ j reply, cache j = some reply → z.2 j = some reply := by
  by_cases h : (Pseudonym.representation pg (cfg.native s) mask).2 = 0
  · rw [pseudonymFromMask_identity cfg pg s w mask h, support_pure, Set.mem_singleton_iff] at supported
    subst z
    constructor
    · intro _ hSome
      cases hSome
    · exact fun _ _ h => h
  · simp only [pseudonymFromMask, h, ite_false, StateT.run_bind, StateT.run_pure,
      mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at supported
    obtain ⟨a, ha, rfl⟩ := supported
    have lookup := scalarStep_support _ _ ha
    refine ⟨fun proof eq => ?_, lookup.2⟩
    cases Option.some.inj eq
    refine ⟨a.1, ?_, pseudonym_accepts cfg pg s w mask hw h a.1⟩
    change a.2 (scalarKey 2 (cfg.payload s ((Pseudonym.fs pg).firstMsg (cfg.native s) _))) = _
    rw [Pseudonym.recompute_honest pg (cfg.native s) w mask hw]
    exact lookup.1

/-- The mask distribution is supplied separately so the same stage can use uniform fields or
    the profile's wide-octet reduction. -/
noncomputable def pseudonymFromSampler (sample : ProbComp (Pseudonym.Openings BLSScalar k)) :
    ScalarRun Device (Option (Pseudonym.Proof BLSScalar k)) := do
  let mask ← StateT.lift sample
  pseudonymFromMask cfg pg s w mask

/-- PM's abort probability depends only on the masks, for every reached prefix cache. -/
theorem pseudonymFromSampler_abort (sample : ProbComp (Pseudonym.Openings BLSScalar k))
    (cache : Cache Key (FieldWord × Device)) :
    Pr{let z ← (pseudonymFromSampler cfg pg s w sample).run cache}[z.1 = none] =
      Pr{let mask ← sample}[(Pseudonym.representation pg (cfg.native s) mask).2 = 0] := by
  classical
  simp only [pseudonymFromSampler, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind]
  have equality := prEvent_bind_congr sample
    (fun mask => (pseudonymFromMask cfg pg s w mask).run cache)
    (fun mask => (pure mask : ProbComp _)) (fun z => z.1 = none)
    (fun mask => (Pseudonym.representation pg (cfg.native s) mask).2 = 0) ?_
  · simpa only [bind_pure] using equality
  · intro mask
    by_cases h : (Pseudonym.representation pg (cfg.native s) mask).2 = 0
    · rw [pseudonymFromMask_identity cfg pg s w mask h]
      simp [h]
    · simp only [prEvent_pure, h, ite_false]
      apply (prEvent_eq_zero_iff _ _).mpr
      intro z hz
      simp only [pseudonymFromMask, h, ite_false, StateT.run_bind, StateT.run_pure,
        mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
      obtain ⟨_, _, rfl⟩ := hz
      exact Option.some_ne_none _

/-- Uniform masks incur at most one inverse field order, independently of prior ROM calls. -/
theorem pseudonym_uniform_abort_le [SampleableType (Pseudonym.Openings BLSScalar k)]
    (hw : Pseudonym.ValidWitness pg (cfg.native s) w) (cache : Cache Key (FieldWord × Device)) :
    Pr{let z ← (pseudonymFromSampler cfg pg s w ($ᵗ Pseudonym.Openings BLSScalar k)).run cache}[z.1 = none] ≤
      (Fintype.card BLSScalar : ℝ≥0∞)⁻¹ := by
  rw [pseudonymFromSampler_abort]
  let L := (LinearMap.snd BLSScalar (Fin k → BlsG1) BlsG1).comp (Pseudonym.representation pg (cfg.native s))
  have direction : L w ≠ 0 := by
    change (Pseudonym.representation pg (cfg.native s) w).2 ≠ 0
    rw [hw.2.2]
    exact hw.1.2.2.2.2.1
  exact Pseudonym.uniform_linear_fiber_le L w direction 0

end Pseudonym

end DeviceBinding.AcceptedTranscript.G2
