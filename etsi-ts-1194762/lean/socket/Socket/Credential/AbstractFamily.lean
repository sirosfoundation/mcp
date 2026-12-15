-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AsymptoticLoss
import Socket.Credential.LocalParameters

/-! # Security-parameter families of disclosure presentations

The number of committed positions and local proofs may grow. A family
fixes one typed request per parameter. The local bounds are uniform
over the active coordinates and each applicable input, including all
public keys for the fixed request. Admission of the projected provers
and the actual binding clients must be justified by the application.
No definition below assigns a running time to an oracle computation. -/

namespace Socket.Credential.Disclosure.Abstract

open Filter OracleComp OracleSpec ENNReal Independent

structure FamilyPoint where
  F : Type
  R : Type
  U : Type
  G : Type
  PK : Type
  A : Type
  Context : Type
  [msgEq : DecidableEq F]
  L : ℕ
  N : ℕ
  P : ℕ
  S : Fin (P+1) → Type
  Y : Fin (P+1) → Type
  request : Request F PK A Context L N P
  commit : Commitment F R U G
  system : System (R := R) (G := G) (U := U) request S Y

namespace FamilyPoint
attribute [local instance] msgEq
variable (x : FamilyPoint)

abbrev Keys := x.PK
abbrev Witness := x.request.Witness
abbrev Sim := Simulator (G := x.G) (U := x.U) x.request x.S x.Y
abbrev PublicProver (T : Type) := Prover x.U x.G x.PK T x.N x.S x.Y
abbrev Read (T : Type) := Readers x.request x.R x.U T x.S
abbrev BindClient := x.U → ProbComp (Option (OpeningPair x.F x.R))

def complete := ∀ u ∈ support x.commit.setup, ∀ k : x.Keys,
  Perfect x.request x.commit x.system u k

def localSimulates (s : x.Sim) (a : ℝ≥0∞) := ∀ u ∈ support x.commit.setup, ∀ k : x.Keys,
  LocalPrivacy x.request x.commit x.system s u k (fun _ => a)

def hides (a : ℝ≥0∞) := ∀ u ∈ support x.commit.setup, ∀ m : x.F,
  distance (x.commit.apply u m <$> x.commit.coins u) (x.commit.dummy u) ≤ a

def real (k : x.Keys) (w : x.Witness) := present x.request x.commit x.system k w

def simulated (s : x.Sim) (k : x.Keys) := simulate x.request x.commit s k

def Honest := ∀ (k : x.Keys) (w : x.Witness), x.request.Valid k w →
  Pr{let z ← x.real k w}[accepted x.request x.system z.1 k z.2] = 1

def Simulates (s : x.Sim) (a : ℝ≥0∞) := ∀ (k : x.Keys) (w : x.Witness), x.request.Valid k w →
  distance (x.real k w) (x.simulated s k) ≤ a

variable {T : Type} (b : x.PublicProver T) (e : x.Read T)

def program : x.BindClient := client x.request x.system b e

noncomputable def advantage (a : x.BindClient) : ℝ≥0∞ :=
  Pr{let z ← (x.commit.setup >>= fun u => Prod.mk u <$> a u)}[Win x.commit z.1 z.2]

noncomputable def projectedError (i : Fin (x.P+1)) :=
  localAdvantage x.request x.commit x.system b i (e i)

def exactOriginal :=
  Prod.fst <$> joint x.request x.commit x.system b e =ᵈ original x.request x.commit x.system b

noncomputable def failure : ℝ≥0∞ :=
  Pr{let z ← joint x.request x.commit x.system b e}[
    accepts x.request x.system z.1 ∧
    ¬ Returned x.request x.commit z.1.common z.1.key z.1.vector z.2]

theorem honest (h : x.complete) : x.Honest :=
  fun k w ok => perfect x.request x.commit x.system k (fun u hu => h u hu k) w ok

theorem private_view {s : x.Sim} {a h : ℝ≥0∞} (loc : x.localSimulates s a)
    (hide : x.hides h) :
    x.Simulates s ((∑ _ : Fin (x.P+1), a) + ∑ _ : Fin x.N, h) :=
  fun k w ok => privacy x.request x.commit x.system s k _ _
    (fun u hu => loc u hu k) (fun u hu _ => hide u hu) w ok

theorem jointBound :
    x.exactOriginal b e ∧ x.failure b e ≤
      (∑ i, x.projectedError b e i) + x.advantage (x.program b e) := by
  have law := knowledge x.request x.commit x.system b e
  unfold projectedError
  simp only [localAdvantage_eq]
  exact law

end FamilyPoint

namespace Family
variable (x : ℕ → FamilyPoint)

theorem perfect (each : ∀ n, (x n).complete) : ∀ n, (x n).Honest :=
  fun n => (x n).honest (each n)

theorem simulate
    (slots : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (width : Cslib.PolynomiallyBounded fun n => (x n).N)
    (a h : ℕ → ℝ≥0∞) (small : negligible a) (hidden : negligible h)
    (loc : ∀ n, ∃ s : (x n).Sim, (x n).localSimulates s (a n))
    (hide : ∀ n, (x n).hides (h n)) :
    ∃ (s : ∀ n, (x n).Sim) (loss : ℕ → ℝ≥0∞), negligible loss ∧
      ∀ n, (x n).Simulates (s n) (loss n) := by
  choose s ok using loc
  have es := slotSum_negligible (a := fun n _ => a n) slots small
    (Eventually.of_forall fun _ _ => le_rfl)
  have eh := slotSum_negligible (a := fun n _ => h n) width hidden
    (Eventually.of_forall fun _ _ => le_rfl)
  exact ⟨s,_,es.add eh,fun n => (x n).private_view (ok n) (hide n)⟩

/-- Security of the actual binding client is a separate premise.
An admissible family of client programs can, for example, be the
one for which a runtime theorem is available externally. -/
theorem knowledge
    (slots : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (T : ℕ → Type) (b : ∀ n, (x n).PublicProver (T n))
    (e : ∀ n, (x n).Read (T n))
    (a : ℕ → ℝ≥0∞) (small : negligible a)
    (uniform : ∀ᶠ n in atTop, ∀ i, (x n).projectedError (b n) (e n) i ≤ a n)
    (allowed : ((n : ℕ) → (x n).BindClient) → Prop)
    (clientOK : allowed (fun n => (x n).program (b n) (e n)))
    (binding : ∀ r, allowed r → negligible fun n => (x n).advantage (r n)) :
    (∀ n, (x n).exactOriginal (b n) (e n)) ∧
    negligible fun n => (x n).failure (b n) (e n) := by
  have bound := fun n => (x n).jointBound (b n) (e n)
  have es := slotSum_negligible slots small uniform
  exact ⟨fun n => (bound n).1,negligible_of_eventuallyLE
    (Eventually.of_forall fun n => (bound n).2) (es.add (binding _ clientOK))⟩

/-- Quantify over whole families, retaining the admissibility
conditions on both the readers and the binding client. The application
must justify the closure of its chosen resource classes. -/
theorem extractors
    (slots : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (T : ℕ → Type)
    (provers : ((n : ℕ) → (x n).PublicProver (T n)) → Prop)
    (readers : ((n : ℕ) → (x n).Read (T n)) → Prop)
    (allowed : ((n : ℕ) → (x n).BindClient) → Prop)
    (localProofs : ∀ b, provers b → ∃ e, readers e ∧
      ∃ a : ℕ → ℝ≥0∞, negligible a ∧
      ∀ᶠ n in atTop, ∀ i, (x n).projectedError (b n) (e n) i ≤ a n)
    (closed : ∀ b e, provers b → readers e →
      allowed (fun n => (x n).program (b n) (e n)))
    (binding : ∀ r, allowed r → negligible fun n => (x n).advantage (r n)) :
    ∀ b, provers b → ∃ e, readers e ∧
      (∀ n, (x n).exactOriginal (b n) (e n)) ∧
      negligible fun n => (x n).failure (b n) (e n) := by
  intro b ok
  obtain ⟨e,good,a,small,uniform⟩ := localProofs b ok
  exact ⟨e,good,knowledge x slots T b e a small uniform allowed (closed b e ok good) binding⟩

end Family
end Socket.Credential.Disclosure.Abstract
