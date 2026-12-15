-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.DisclosureKnowledge

/-! # Replacing a credential core behind a fixed public interface

An installation fixes a message space, signed positions, module views,
public context, gate and Pedersen parameters. A module can use the full
public context and its own ordered view. It has no additional input for
a scheme-specific key or core transcript.

The replacement may change the credential, issuer public key and proof
types. Its own authentication and proof properties still have to be
established. In particular a module that hashes a core-specific proof
into its statement needs a separate correspondence argument. -/

namespace Socket.Credential.Disclosure

open Independent OracleComp OracleSpec ENNReal

structure Plugin (F G Context Aux Package : Type) (N W : ℕ) where
  produce : PedGens G → ((Context × (Fin N → G)) × (Fin W → G)) →
    (Fin W → F × F) → Aux → ProbComp Package
  check : PedGens G → ((Context × (Fin N → G)) × (Fin W → G)) → Package → Prop
  simulate : PedGens G → ((Context × (Fin N → G)) × (Fin W → G)) → ProbComp Package

namespace Request

variable {F G PK Cred Context PK' Cred' B B' : Type} {L N P : ℕ} {Y : Fin P → Type}
  (X : Request F PK Cred Context L N P)

/-- Keep the entire request, apart from the issuer's authentication relation. -/
def replace (v : PK' → (Fin L → F) → Cred' → Prop) : Request F PK' Cred' Context L N P :=
  ⟨X.context,v,X.revealed,X.committed,X.width,X.select,X.Aux,X.predicate,
    X.unique,X.distinct,X.disjoint,X.subset⟩

def reissue (v : PK' → (Fin L → F) → Cred' → Prop) (w : X.Witness) (a : Cred') :
    (X.replace v).Witness := ⟨w.messages,a,w.aux⟩

theorem reissue_valid {pk : PK} (w : X.Witness) (old : X.Valid pk w)
    (v : PK' → (Fin L → F) → Cred' → Prop) {pk' : PK'} {a : Cred'} (signed : v pk' w.messages a) :
    (X.replace v).Valid pk' (X.reissue v w a) := ⟨signed,old.2⟩

structure Core (G B : Type) where
  produce : PedGens G → PK → X.Inputs G 0 → (Fin N → F × F) →
    ((Fin L → F) × Cred) → ProbComp B
  check : PedGens G → PK → X.Inputs G 0 → B → Prop
  simulate : PedGens G → PK → X.Inputs G 0 → ProbComp B

abbrev Plugins (G : Type) (Y : Fin P → Type) :=
  ∀ p, Plugin F G Context (X.Aux p) (Y p) N (X.width p)

abbrev Packages (B : Type) (Y : Fin P → Type) : Fin (P+1) → Type := Fin.cases B Y

variable (gate : PedGens G → (Fin N → G) → Bool) (C : X.Core G B) (M : X.Plugins G Y)

def install : X.Protocol G (Packages B Y) where
  gate g _ := gate g
  produce := Fin.cases (motive := fun i =>
    PedGens G → PK → X.Inputs G i → (Fin (X.arity i) → F × F) → X.Secret i → ProbComp (Packages B Y i))
    C.produce (fun p g _ => (M p).produce g)
  check := Fin.cases (motive := fun i =>
    PedGens G → PK → X.Inputs G i → Packages B Y i → Prop)
    C.check (fun p g _ => (M p).check g)

def installSimulator : X.Simulator G (Packages B Y) :=
  Fin.cases (motive := fun i => PedGens G → PK → X.Inputs G i → ProbComp (Packages B Y i))
    C.simulate (fun p g _ => (M p).simulate g)

variable (v : PK' → (Fin L → F) → Cred' → Prop) (C' : (X.replace v).Core G B')

/-- Relate the *joint* module view, retaining the original commitment
vector and any abort. This is projection, not the full presentation. -/
def moduleView (t : Layout.Transcript G N (Packages B Y)) : Layout.Transcript G N Y :=
  (t.1,t.2.map fun y p => y p.succ)

private theorem release_tail (g : (Fin N → G) → Bool) (c : Fin N → G)
    (k : ∀ i, ProbComp (Packages B Y i)) :
    moduleView <$> (Layout.release (Y := Packages B Y) ⟨fun _ => N,fun _ => id,g⟩ c k) =ᵈ
      Layout.release (Y := Y) ⟨fun _ => N,fun _ => id,g⟩ c (fun p => k p.succ) := by
  simp only [Layout.release]
  split
  next =>
    rw [packages,Functor.map_map,map_bind]
    have drop (a : Packages B Y 0) (t : ∀ p : Fin P, Packages B Y p.succ) :
        moduleView (B := B) (Y := Y) (c,some (Fin.cons (α := Packages B Y) a t)) = (c,some t) := by
      have tail : (fun p : Fin P => Fin.cons (α := Packages B Y) a t p.succ) = t :=
        funext fun p => Fin.cons_succ a t p
      exact congrArg (fun v => (c,some v)) tail
    simp only [Functor.map_map,drop]
    exact EvalDistEq.bind_const (k 0) _
  next => rw [map_pure]; exact EvalDistEq.rfl

variable [Field F] [AddCommGroup G] [Module F G] [SampleableType F]

/-- At identical signed values and auxiliary inputs, replacing the core
preserves the law of the whole module subtranscript. There is no equality
claim for core-specific outputs. -/
theorem moduleView_reissue (pg : PedGens G) (pk : PK) (pk' : PK') (w : X.Witness) (a : Cred') :
    moduleView <$> (X.install gate C M).present pg pk w =ᵈ
      moduleView <$> ((X.replace v).install gate C' M).present pg pk' (X.reissue v w a) := by
  simp only [Protocol.present, Layout.present,map_bind]
  refine EvalDistEq.bind_right _ fun r => ?_
  let c := commitments pg (w.messages ∘ X.committed) r
  let k := (X.install gate C M).layout pg pk
  let k' := ((X.replace v).install gate C' M).layout pg pk'
  let left := k.realPackages ((X.install gate C M).localProver pg pk)
    (w.messages ∘ X.committed) r (X.secrets w) c
  let right := k'.realPackages (((X.replace v).install gate C' M).localProver pg pk')
    (w.messages ∘ X.committed) r ((X.replace v).secrets (X.reissue v w a)) c
  exact (release_tail (B := B) (Y := Y) (gate pg) c left).trans
    (release_tail (B := B') (Y := Y) (gate pg) c right).symm

theorem simulatedView_replace (pg : PedGens G) (pk : PK) (pk' : PK') :
    moduleView <$> (X.install gate C M).simulate pg pk (X.installSimulator C M) =ᵈ
      moduleView <$> ((X.replace v).install gate C' M).simulate pg pk'
        ((X.replace v).installSimulator C' M) := by
  simp only [Protocol.simulate, Layout.simulate,map_bind]
  refine EvalDistEq.bind_right _ fun r => ?_
  let c := commitments pg (0 : Fin N → F) r
  let k := (X.install gate C M).layout pg pk
  let k' := ((X.replace v).install gate C' M).layout pg pk'
  let left := k.simPackages ((X.install gate C M).localSimulator pg pk (X.installSimulator C M)) c
  let right := k'.simPackages (((X.replace v).install gate C' M).localSimulator pg pk'
    ((X.replace v).installSimulator C' M)) c
  exact (release_tail (B := B) (Y := Y) (gate pg) c left).trans
    (release_tail (B := B') (Y := Y) (gate pg) c right).symm

/-- Obligations checked once for the modules. No key, credential or
core proof is supplied, even in the local statement test. -/
def PluginLaws (pg : PedGens G) (ε δ : Fin P → ℝ≥0∞) : Prop :=
  ∀ p c op u, gate pg c = true →
    (∀ i, Opens pg (c (X.select p i)) (op i)) →
    X.predicate p (List.ofFn fun i => (op i).1) u →
    let input := ((X.context,c),c ∘ X.select p)
    let real := (M p).produce pg input op u
    Pr{let y ← real}[¬ (M p).check pg input y] ≤ ε p ∧
      distance real ((M p).simulate pg input) ≤ δ p

/-- Only these completeness and privacy obligations are new when
installing another authentication scheme behind this interface. -/
def CoreLaws (pg : PedGens G) (pk : PK) (a b : ℝ≥0∞) : Prop :=
  ∀ c op u, gate pg c = true → X.Local pg pk 0 c op u →
    let input := X.publicInput 0 c
    let real := C.produce pg pk input op u
    Pr{let y ← real}[¬ C.check pg pk input y] ≤ a ∧
      distance real (C.simulate pg pk input) ≤ b

omit [SampleableType F] in
theorem pluginLaws_replace (pg : PedGens G) (ε δ : Fin P → ℝ≥0∞) :
    (X.replace v).PluginLaws gate M pg ε δ ↔ X.PluginLaws gate M pg ε δ := Iff.rfl

/-- Public predicates on the same vector, one gate, one simulator. -/
theorem installedGuarantees (pg : PedGens G) (pk : PK)
    (onto : Function.Surjective fun a : F => a • pg.Y1)
    (a b : ℝ≥0∞) (ε δ : Fin P → ℝ≥0∞)
    (main : X.CoreLaws gate C pg pk a b) (others : X.PluginLaws gate M pg ε δ)
    (w : X.Witness) (valid : X.Valid pk w) :
    let A := X.install gate C M
    Pr{let t ← A.present pg pk w}[¬ A.accepts pg pk t] ≤
      Pr{let r ← ($ᵗ (Fin N → F) : ProbComp _)}[
        gate pg (commitments pg (w.messages ∘ X.committed) r) = false] + (a + ∑ p, ε p) ∧
    distance (A.present pg pk w) (A.simulate pg pk (X.installSimulator C M)) ≤ b + ∑ p, δ p := by
  let e : Fin (P+1) → ℝ≥0∞ := Fin.cons a ε
  let d : Fin (P+1) → ℝ≥0∞ := Fin.cons b δ
  have total : ∑ i, e i = a + ∑ p, ε p := by simp [e,Fin.sum_univ_succ]
  have privacyLoss : ∑ i, d i = b + ∑ p, δ p := by simp [d,Fin.sum_univ_succ]
  rw [← total,← privacyLoss]
  constructor
  · refine (X.install gate C M).completeness pg pk e ?_ w valid
    intro i c op u ok h
    cases i using Fin.cases with
    | zero => exact (main c op u ok h).1
    | succ p => exact (others p c op u ok h.1 h.2).1
  · refine (X.install gate C M).privacy pg pk onto (X.installSimulator C M) d ?_ w valid
    intro i c op u ok h
    cases i using Fin.cases with
    | zero => exact (main c op u ok h).2
    | succ p => exact (others p c op u ok h.1 h.2).2

/-- Reuse the old module proofs unchanged. Only the replacement
credential must verify on that vector. The new core supplies its own
two local bounds. The projected knowledge game remains a separate test. -/
theorem replacementGuarantees (pg : PedGens G) (pk : PK) (pk' : PK')
    (onto : Function.Surjective fun a : F => a • pg.Y1)
    (a b : ℝ≥0∞) (ε δ : Fin P → ℝ≥0∞)
    (otherProofs : X.PluginLaws gate M pg ε δ)
    (newCore : (X.replace v).CoreLaws gate C' pg pk' a b)
    (w : X.Witness) (old : X.Valid pk w) (cred : Cred') (issued : v pk' w.messages cred) :
    let A := (X.replace v).install gate C' M
    let new := X.reissue v w cred
    Pr{let t ← A.present pg pk' new}[¬ A.accepts pg pk' t] ≤
      Pr{let r ← ($ᵗ (Fin N → F) : ProbComp _)}[
        gate pg (commitments pg (w.messages ∘ X.committed) r) = false] + (a + ∑ p, ε p) ∧
    distance (A.present pg pk' new)
      (A.simulate pg pk' ((X.replace v).installSimulator C' M)) ≤ b + ∑ p, δ p :=
  (X.replace v).installedGuarantees gate C' M pg pk' onto a b ε δ newCore
    ((X.pluginLaws_replace gate M v pg ε δ).mpr otherProofs) _ (X.reissue_valid w old v issued)

end Request
end Socket.Credential.Disclosure
