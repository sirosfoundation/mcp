-- SPDX-License-Identifier: Apache-2.0
import Spec.Presentation.Composition

/-!
One original run, with an occurrence for the credential and each installed
predicate. Repeated uses of the same provider have distinct indices.
The package contains data only. Alignment compares individual scores
before any sum or security parameter appears.
-/

namespace Spec
open OracleComp OracleSpec ENNReal

structure Reading {n : ℕ} (g : Fin n → Game) (b : Binding) where
  Tape : Fin n → Type
  client : ∀ i, (g i).Client (Tape i)
  Run : Type
  sample : (∀ i, (g i).Reader (Tape i)) → ProbComp Run
  failed : Run → Prop
  missed : Fin n → Run → Prop
  conflict : Run → Prop
  report : (∀ i, (g i).Reader (Tape i)) → b.Client

namespace Reading
variable {n : ℕ} {g : Fin n → Game} {b : Binding} (d : Reading g b)

abbrev Readers := ∀ i, (g i).Reader (d.Tape i)

def Allowed (r : d.Readers) : Prop :=
  ∀ i, (g i).allowed _ (d.client i) (r i)

noncomputable def error (r : d.Readers) :=
  Pr{let z ← d.sample r}[d.failed z]

/-- Comparison of the original evidence is deterministic. Results for
the local and binding experiments are aligned on this very sample. -/
def Aligned : Prop :=
  (∀ z, d.failed z → (∃ i, d.missed i z) ∨ d.conflict z) ∧
  (∀ r : d.Readers, ∀ i, Pr{let z ← d.sample r}[d.missed i z] ≤
    (g i).loss _ (d.client i) (r i)) ∧
  (∀ r, Pr{let z ← d.sample r}[d.conflict z] = b.advantage (d.report r))

def Closed : Prop :=
  (∀ i, (g i).eligible _ (d.client i)) ∧
  (∀ r, d.Allowed r → b.allowed (d.report r))

end Reading

/-- After an eligible client is fixed, the public route erases any
extra evidence in the assembled answer. -/
structure PublicReading {n : ℕ} (g : Fin n → Game) (b : Binding) (j : Game) where
  atClient : ∀ T, j.Client T → Reading g b
  output : ∀ T p, (atClient T p).Readers → j.Reader T

/-- Actual issuance can require richer answers and a different tape.
Its registration conditions are independent of public eligibility. -/
structure IssuedReading {n : ℕ} (g : Fin n → Game) (b : Binding) (a : Issuance) where
  trial : Reading g b
  output : trial.Readers → a.Reader

variable {n : ℕ} {g : Fin n → Game} {b : Binding} {j : Game} {a : Issuance}

def PublicReading.Sound (p : PublicReading g b j) : Prop :=
  ∀ T q, j.eligible T q →
    let d := p.atClient T q
    d.Aligned ∧ d.Closed ∧
    ∀ r, d.Allowed r → j.allowed T q (p.output T q r) ∧
      j.loss T q (p.output T q r) ≤ d.error r

def IssuedReading.Sound (p : IssuedReading g b a) : Prop :=
  p.trial.Aligned ∧ p.trial.Closed ∧ a.Accounting ∧
  ∀ r, a.readerLoss (p.output r) ≤ p.trial.error r

end Spec
