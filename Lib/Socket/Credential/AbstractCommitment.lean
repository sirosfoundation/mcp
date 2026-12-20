-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PublicParameters
import Socket.Credential.DisclosurePrograms

/-! # Committed disclosure with independently generated public parameters

Arbitrary message, coin, commitment and public parameter types.
The same typed request can now be used outside a scalar field.
At each coordinate we assume a hiding bound against a common public
dummy distribution. A duplicate value need not have unique coins.
Local verification, completeness and privacy use the exact subset of
the original commitments, in order, and all commitments as context. -/

namespace Socket.Credential.Disclosure.Abstract

open Independent OracleComp OracleSpec ENNReal MeasureTheory

variable {F R U G PK A Context : Type} {L N P : ℕ}

structure Commitment (F R U G : Type) where
  setup : ProbComp U
  coins : U → ProbComp R
  apply : U → F → R → G
  dummy : U → ProbComp G

namespace Commitment
variable (c : Commitment F R U G)

def vector (u : U) (m : Fin N → F) (r : Fin N → R) : Fin N → G :=
  fun i => c.apply u (m i) (r i)

def tape (N : ℕ) (u : U) : ProbComp (Fin N → R) := packages (fun _ => c.coins u)

def zeros (N : ℕ) (u : U) : ProbComp (Fin N → G) := packages (fun _ => c.dummy u)

theorem product_map {n : ℕ} (f : Fin n → R → G) (a : Fin n → ProbComp R) :
    (fun r : Fin n → R => fun i => f i (r i)) <$> packages a =
      packages (fun i => f i <$> a i) := by
  induction n with
  | zero =>
    simp only [packages,map_pure]
    exact congrArg pure (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [packages,packages,bind_map_left,map_bind]
    refine congrArg (fun k => a 0 >>= k) ?_
    funext x
    rw [← ih (fun i => f i.succ) (fun i => a i.succ)]
    simp only [Functor.map_map]
    congr 1
    funext t i
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]
    | succ i => simp only [Fin.cons_succ]

/-- Charge each signed position once, even when many modules use it. -/
theorem vector_hiding (u : U) (m : Fin N → F) (η : Fin N → ℝ≥0∞)
    (hide : ∀ i, distance (c.apply u (m i) <$> c.coins u) (c.dummy u) ≤ η i) :
    distance (c.vector u m <$> c.tape N u) (c.zeros N u) ≤ ∑ i, η i := by
  have eq := product_map (fun i => c.apply u (m i)) (fun _ => c.coins u)
  exact (congrArg (fun a => distance a (c.zeros N u)) eq).trans_le
    (packages_distance _ _ η hide)

end Commitment

variable (X : Request F PK A Context L N P) (c : Commitment F R U G)
  {S Y : Fin (P+1) → Type}

/-- Full public vector in the context. Entry zero sees the core inputs.
Every other entry receives its own ordered subset and predicate auxiliary. -/
structure System (S Y : Fin (P+1) → Type) where
  params : U → ∀ i, ProbComp (S i)
  prove : U → PK → (i : Fin (P+1)) → S i → X.Inputs G i →
    (Fin (X.arity i) → F × R) → X.Secret i → ProbComp (Y i)
  check : U → PK → (i : Fin (P+1)) → S i → X.Inputs G i → Y i → Prop

structure Simulator (S Y : Fin (P+1) → Type) where
  params : U → ∀ i, ProbComp (S i)
  prove : U → PK → (i : Fin (P+1)) → S i → X.Inputs G i → ProbComp (Y i)

def Conditions (pk : PK) : ∀ i, (Fin (X.arity i) → F × R) → X.Secret i → Prop :=
  Fin.cases (motive := fun i => (Fin (X.arity i) → F × R) → X.Secret i → Prop)
    (fun op u => X.verify pk u.1 u.2 ∧ (∀ a ∈ X.revealed, u.1 a.1 = a.2) ∧
      ∀ j, (op j).1 = u.1 (X.committed j))
    (fun p op a => X.predicate p (List.ofFn fun j => (op j).1) a)

def Local (u : U) (pk : PK) (i : Fin (P+1)) (v : Fin N → G)
    (op : Fin (X.arity i) → F × R) (aux : X.Secret i) : Prop :=
  (∀ j, (X.publicInput i v).2 j = c.apply u (op j).1 (op j).2) ∧
  Conditions X pk i op aux

def openings (w : X.Witness) (r : Fin N → R) (i : Fin (P+1)) (j : Fin (X.arity i)) : F × R :=
  (w.messages (X.committed (X.columns i j)),r (X.columns i j))

def view (u : U) (w : X.Witness) := c.vector u (w.messages ∘ X.committed)

theorem valid_local (u : U) (pk : PK) (w : X.Witness) (h : X.Valid pk w)
    (r : Fin N → R) (i : Fin (P+1)) :
    Local X c u pk i (view X c u w r) (openings X w r i) (X.secrets w i) := by
  refine ⟨fun _ => rfl,?_⟩
  cases i using Fin.cases with
  | zero => exact ⟨h.1,h.2.1,fun _ => rfl⟩
  | succ p => exact h.2.2 p

abbrev Transcript (N : ℕ) (G : Type) (S Y : Fin (P+1) → Type) :=
  (Fin N → G) × (∀ i, Pack S Y i)

variable (d : System (R := R) (G := G) (U := U) X S Y)
  (s : Simulator (G := G) (U := U) X S Y) (u : U) (pk : PK)

def checks (i : Fin (P+1)) (a : S i) (v : Fin N → G) :=
  d.check u pk i a (X.publicInput i v)

def accepted : Transcript N G S Y → Prop := verifies (checks X d u pk)

def presentAt (w : X.Witness) : ProbComp (Transcript N G S Y) :=
  twoStage (d.params u) (c.tape N u) (view X c u w)
    (fun r i a => d.prove u pk i a (X.publicInput i (view X c u w r))
      (openings X w r i) (X.secrets w i))

def simulateAt : ProbComp (Transcript N G S Y) :=
  twoStage (s.params u) (c.zeros N u) id
    (fun v i a => s.prove u pk i a (X.publicInput i v))

def localReal (i : Fin (P+1)) (v : Fin N → G)
    (op : Fin (X.arity i) → F × R) (aux : X.Secret i) :=
  packet (d.params u i) (fun a => d.prove u pk i a (X.publicInput i v) op aux)

def localSim (i : Fin (P+1)) (v : Fin N → G) :=
  packet (s.params u i) (fun a => s.prove u pk i a (X.publicInput i v))

def LocalPrivacy (loss : Fin (P+1) → ℝ≥0∞) : Prop :=
  ∀ i v op a, Local X c u pk i v op a →
    distance (localReal X d u pk i v op a) (localSim X s u pk i v) ≤ loss i

def LocalCompleteness (loss : Fin (P+1) → ℝ≥0∞) : Prop :=
  ∀ i v op a, Local X c u pk i v op a →
    Pr{let z ← localReal X d u pk i v op a}[¬ checks X d u pk i z.1 v z.2] ≤ loss i

def Perfect : Prop :=
  ∀ i v op a, Local X c u pk i v op a →
    Pr{let z ← localReal X d u pk i v op a}[checks X d u pk i z.1 v z.2] = 1

theorem completenessAt (ε : Fin (P+1) → ℝ≥0∞)
    (complete : LocalCompleteness X c d u pk ε) (w : X.Witness) (h : X.Valid pk w) :
    Pr{let z ← presentAt X c d u pk w}[¬ accepted X d u pk z] ≤ ∑ i, ε i :=
  twoStage_complete _ _ _ _ _ ε (fun r _ i =>
    complete i _ _ _ (valid_local X c u pk w h r i))

theorem perfectAt (complete : Perfect X c d u pk) (w : X.Witness) (h : X.Valid pk w) :
    Pr{let z ← presentAt X c d u pk w}[accepted X d u pk z] = 1 :=
  twoStage_perfect _ _ _ _ _ (fun r _ i =>
    complete i _ _ _ (valid_local X c u pk w h r i))

theorem privacyAt (δ : Fin (P+1) → ℝ≥0∞) (η : Fin N → ℝ≥0∞)
    (proofs : LocalPrivacy X c d s u pk δ)
    (hide : ∀ i : Fin N, ∀ m : F, distance (c.apply u m <$> c.coins u) (c.dummy u) ≤ η i)
    (w : X.Witness) (h : X.Valid pk w) :
    distance (presentAt X c d u pk w) (simulateAt X c s u pk) ≤
      (∑ i, δ i) + ∑ j, η j :=
  twoStage_privacy _ _ _ _ _ _ _ _ δ
    (c.vector_hiding u (w.messages ∘ X.committed) η fun j => hide j _)
    (fun r _ i => proofs i _ _ _ (valid_local X c u pk w h r i))

/-- The same commitment setup is sampled publicly in both experiments.
The component setup distributions can differ. The statements and
witness are fixed independently of the fresh setup samples. -/
def present (w : X.Witness) : ProbComp (U × Transcript N G S Y) := do
  let a ← c.setup
  Prod.mk a <$> presentAt X c d a pk w

def simulate : ProbComp (U × Transcript N G S Y) := do
  let a ← c.setup
  Prod.mk a <$> simulateAt X c s a pk

theorem perfect (each : ∀ a ∈ support c.setup, Perfect X c d a pk)
    (w : X.Witness) (h : X.Valid pk w) :
    Pr{let z ← present X c d pk w}[accepted X d z.1 pk z.2] = 1 := by
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz
  rw [present,mem_support_bind_iff] at hz
  obtain ⟨a,ha,tail⟩ := hz
  rw [support_map] at tail
  obtain ⟨v,hv,rfl⟩ := tail
  exact (prEvent_eq_one_iff _ _).mp (perfectAt X c d a pk (each a ha) w h) v hv

theorem privacy (δ : Fin (P+1) → ℝ≥0∞) (η : Fin N → ℝ≥0∞)
    (proofs : ∀ a ∈ support c.setup, LocalPrivacy X c d s a pk δ)
    (hide : ∀ a ∈ support c.setup, ∀ i : Fin N, ∀ m : F,
      distance (c.apply a m <$> c.coins a) (c.dummy a) ≤ η i)
    (w : X.Witness) (h : X.Valid pk w) :
    distance (present X c d pk w) (simulate X c s pk) ≤
      (∑ i, δ i) + ∑ j, η j := by
  let : MeasurableSpace U := ⊤
  let : MeasurableSpace (U × Transcript N G S Y) := ⊤
  have bound := measureETVDist_bind_bind_le_lintegral c.setup
    (fun a => Prod.mk a <$> presentAt X c d a pk w)
    (fun a => Prod.mk a <$> simulateAt X c s a pk)
    Measurable.of_discrete Measurable.of_discrete (fun _ => (∑ i, δ i) + ∑ j, η j)
    (ae_evalDist_of_forall_mem_support c.setup fun a ha =>
      (distance_map _ _ _).trans (privacyAt X c d s a pk δ η (proofs a ha) (hide a ha) w h))
  simp at bound
  exact bound

theorem completeness (ε : Fin (P+1) → ℝ≥0∞)
    (each : ∀ a ∈ support c.setup, LocalCompleteness X c d a pk ε)
    (w : X.Witness) (h : X.Valid pk w) :
    Pr{let z ← present X c d pk w}[¬ accepted X d z.1 pk z.2] ≤ ∑ i, ε i := by
  let : MeasurableSpace U := ⊤
  rw [present,prEvent_bind_eq_lintegral_of_discrete]
  have const : (∫⁻ _ : U, ∑ i, ε i ∂𝒟[c.setup]) = ∑ i, ε i := by simp
  refine le_trans ?_ const.le
  refine lintegral_mono_ae (ae_evalDist_of_forall_mem_support c.setup ?_)
  intro a ha
  rw [prEvent_map]
  exact completenessAt X c d a pk ε (each a ha) w h

/-- With perfect hiding the commitment contribution vanishes,
independently of the number of opened positions. -/
theorem privacy_of_hiding (δ : Fin (P+1) → ℝ≥0∞)
    (proofs : ∀ a ∈ support c.setup, LocalPrivacy X c d s a pk δ)
    (hide : ∀ a ∈ support c.setup, ∀ m : F, c.apply a m <$> c.coins a =ᵈ c.dummy a)
    (w : X.Witness) (h : X.Valid pk w) :
    distance (present X c d pk w) (simulate X c s pk) ≤ ∑ i, δ i := by
  let : MeasurableSpace G := ⊤
  have bound := privacy X c d s pk δ (fun _ => 0) proofs
    (fun a ha _ m => le_of_eq ((measureETVDist_congr (hide a ha m) EvalDistEq.rfl).trans
      (distance_self _))) w h
  simpa only [Finset.sum_const_zero,add_zero] using bound

end Socket.Credential.Disclosure.Abstract
