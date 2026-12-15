-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.UniformComposition

/-! # Knowledge for families chosen before the security parameter

The admissibility predicates apply to entire algorithms indexed by
security parameter and, for the local challenge, by a public role.
Closure is required for the actual projections, readers and reporter.
A polynomial role count suffices to turn negligible *average* extraction
failure into a negligible joint error. No uniformity is deduced from
the existence of unrelated readers at different parameters. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Sequence

open Independent OracleComp OracleSpec ENNReal MeasureTheory Filter

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Composite
variable (x : ℕ → Point)
attribute [local instance] Point.msgEq

abbrev Tapes := ∀ n : ℕ, (x n).Index → Type
abbrev Writers (T : ℕ → Type) := ∀ n, (x n).Writer (T n)
abbrev Readers (T : ℕ → Type) := ∀ n, (x n).Reader (T n)
abbrev Reporters := ∀ n, (x n).Reporter
abbrev Locals (D : Tapes x) := ∀ n, (x n).Writers (D n)
abbrev LocalReaders (D : Tapes x) := ∀ n, (x n).Readers (D n)

structure Policy where
  joint : ∀ T, Writers x T → Prop
  localClient : ∀ D, Locals x D → Prop
  recover : ∀ T, Writers x T → Readers x T → Prop
  read : ∀ D, Locals x D → LocalReaders x D → Prop
  bind : Reporters x → Prop

variable (a : Policy x)

def block (T : ℕ → Type) : Tapes x := fun n => (x n).Coins (T n)

def project {T : ℕ → Type} (b : Writers x T) : Locals x (block x T) :=
  fun n => (x n).split (b n)

def recover {T : ℕ → Type} (b : Writers x T) (r : LocalReaders x (block x T)) :
    Readers x T := fun n => (x n).recover (b n) (r n)

def report {T : ℕ → Type} (b : Writers x T) (r : LocalReaders x (block x T)) :
    Reporters x := fun n => (x n).report (b n) (r n)

structure Closed : Prop where
  projected : ∀ T b, a.joint T b → a.localClient _ (project x b)
  recovery : ∀ T b, a.joint T b → ∀ r, a.read _ (project x b) r →
    a.recover _ b (recover x b r)
  binding : ∀ T b, a.joint T b → ∀ r, a.read _ (project x b) r →
    a.bind (report x b r)

def RandomRole : Prop :=
  ∀ D p, a.localClient D p → ∃ e, a.read D p e ∧
    negligible fun n => (x n).advantage (p n) (e n)

def Secure : Prop :=
  ∀ g, a.bind g → negligible fun n => (x n).breaks (g n)

def Knowledge : Prop :=
  ∀ T b, a.joint T b → ∃ r, a.recover T b r ∧
    negligible fun n => (task (x n).whole (x n).commit).error (pure ()) (b n) (r n)

theorem knowledge
    (poly : Cslib.PolynomiallyBounded fun n => (x n).P+1)
    (closure : Closed x a) (readers : RandomRole x a)
    (binding : Secure x a) : Knowledge x a := by
  intro T b hb
  obtain ⟨r, hr, small⟩ := readers _ _ (closure.projected T b hb)
  refine ⟨recover x b r,closure.recovery T b hb r hr,?_⟩
  have hc := binding _ (closure.binding T b hb r hr)
  exact negligible_of_eventuallyLE
    (Eventually.of_forall fun n => (x n).joint_average (b n) (r n))
    ((small.polynomiallyBounded_mul poly).add hc)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Sequence
