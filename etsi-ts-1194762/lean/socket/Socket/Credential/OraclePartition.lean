-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import Socket.Credential.SeparateRuns

/-! # Joining both cache projections without discarding the table -/

namespace Socket.Credential.OracleImage
open OracleComp OracleSpec

variable {A B H R α β : Type}

structure Partition (A B H : Type) where
  left : A → H
  right : B → H
  read : H → A ⊕ B
  l : ∀ a, read (left a) = .inl a
  r : ∀ b, read (right b) = .inr b
  cover : ∀ h, Sum.elim left right (read h) = h

namespace Partition

variable (p : Partition A B H)

def merge (c : Cache A R) (d : Cache B R) : Cache H R := fun h =>
  Sum.elim c d (p.read h)

theorem identity (σ : Cache H R) :
    p.merge (project p.left σ) (project p.right σ) = σ := by
  funext h
  have hh := p.cover h
  unfold merge
  cases h' : p.read h <;> rw [h'] at hh <;> exact congrArg σ hh

theorem sections (c : Cache A R) (d : Cache B R) :
    project p.left (p.merge c d) = c ∧ project p.right (p.merge c d) = d := by
  constructor <;> funext a <;> simp [merge,project,p.l,p.r]

variable [DecidableEq H] [DecidableEq A] [DecidableEq B] [SampleableType R]

def play (P : OracleComp (unifSpec + (A →ₒ R)) α) (Q : OracleComp (unifSpec + (B →ₒ R)) β) :
    OracleComp (unifSpec + (H →ₒ R)) (α × β) := do
  let a ← simulateQ (translate p.left) P
  let b ← simulateQ (translate p.right) Q
  pure (a,b)

theorem play_law (σ : Cache H R)
    (P : OracleComp (unifSpec + (A →ₒ R)) α) (Q : OracleComp (unifSpec + (B →ₒ R)) β) :
    (simulateQ roImpl (p.play P Q)).run σ =
      (do
        let z ← (simulateQ roImpl P).run (project p.left σ)
        let w ← (simulateQ roImpl Q).run (project p.right σ)
        pure ((z.1,w.1),p.merge z.2 w.2)) := by
  have lf : Function.Injective p.left := by
    intro a b h
    simpa [p.l] using congrArg p.read h
  have rg : Function.Injective p.right := by
    intro a b h
    simpa [p.r] using congrArg p.read h
  have sep : ∀ a b, p.left a ≠ p.right b := by
    intro a b h
    simpa [p.l,p.r] using congrArg p.read h
  let decode : ((α × Cache A R) × (β × Cache B R)) → (α × β) × Cache H R :=
    fun z => ((z.1.1,z.2.1),p.merge z.1.2 z.2.2)
  have both := congrArg (fun t => decode <$> t) (two_runs p.left p.right lf rg sep σ P Q)
  simp only [map_bind,map_pure,decode,p.identity] at both
  simp only [play,simulateQ_bind,StateT.run_bind,simulateQ_pure,StateT.run_pure]
  exact both

end Partition
end Socket.Credential.OracleImage
