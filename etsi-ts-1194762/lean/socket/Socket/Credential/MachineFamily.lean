-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineScore
import Socket.Credential.AsymptoticLoss
import Socket.Credential.PolynomialCutoff

/-! # Private-state families with polynomially truncated public clients

Each index may change the private state type, the credential and its field, the number and
types of modules, the oracle alphabet, and the adversary. Security of
the bounded reduction games is a hypothesis, not a consequence of a
bound on the number of replay calls. -/

open Filter OracleComp OracleSpec ENNReal Star
namespace Socket.Credential

structure StatefulMember where
  F : Type
  G : Type
  Msg : Type
  H : Type
  Chal : Type
  Nonce : Type
  Out : Type
  Resp₁ : Type
  Resp₂ : Type
  [fieldF : Field F]
  [addG : AddCommGroup G]
  [moduleG : Module F G]
  [msg : Inhabited Msg]
  [hashEq : DecidableEq H]
  [chalEq : DecidableEq Chal]
  [chalFin : Fintype Chal]
  [chalInh : Inhabited Chal]
  [chalS : SampleableType Chal]
  [nonceFin : Fintype Nonce]
  [nonceS : SampleableType Nonce]
  L : ℕ
  P : ℕ
  Stmt : Fin (P+1) → Type
  Proof : Fin (P+1) → Type
  Commit : Fin (P+1) → Type
  setting : StarSetting (P+1) Stmt Proof Commit H Chal Out
  scheme : Scheme F L
  pair : Pair scheme G Msg setting
  Tape : Type
  issuer : Machine scheme Resp₁ Resp₂ Tape
  client : UnfAdv H Chal Resp₂ Resp₁ Msg Nonce Out scheme.Public L
  binds : ∀ i, Stmt i → Nonce → Prop
  ν : Fin (P+1) → ℕ
  q₁ : ℕ
  q₂ : ℕ
  d : ℕ
  ℓ : ℕ

namespace StatefulMember
attribute [local instance] fieldF addG moduleG msg hashEq chalEq chalFin chalInh chalS nonceFin nonceS

variable (x : StatefulMember)

structure Admissible : Prop where
  sound : x.pair.Sound
  nonce : NonceBound x.binds x.ν
  mult : HashMult x.setting x.d
  slots : ∀ i, (x.pair.slots i).Bound ∧ (x.pair.slots i).ell ≤ x.ℓ
  phase₁ : ∀ pk, IsQueryBoundP (x.client.phase1 pk) (· matches .inl (.inr _)) x.q₁
  phase₂ : ∀ st n, IsQueryBoundP (x.client.phase2 st n) (· matches .inr _) x.q₂

def pre := x.q₁ * ∑ i, x.ν i
def post := x.d * (x.q₂ + (x.P+1))
def nonceCount := Fintype.card x.Nonce
def answerCount := Fintype.card x.Chal

noncomputable def failure : ℝ≥0∞ :=
  Pr{let z ← x.pair.machineRetained x.issuer x.client x.q₂}[
    x.pair.Accepted x.binds z.1.1 ∧ ¬ x.pair.Certified x.binds z.1]

noncomputable def residual : ℝ≥0∞ :=
  Pr{let z ← x.pair.machineRecovery x.issuer x.client x.q₂}[x.pair.Miss x.binds z.1]

noncomputable def capped (t : ℕ) := x.pair.machineLimitedTerms x.issuer x.client x.q₂ t

theorem decompose (a : x.Admissible) :
    x.failure ≤ (x.pre : ℝ≥0∞) / x.nonceCount +
      (x.post : ℝ≥0∞) * x.ℓ / x.answerCount + x.residual := by
  simpa only [failure,pre,post,nonceCount,answerCount,residual,Nat.cast_mul,Nat.cast_sum,
    Nat.cast_add,Nat.cast_one] using x.pair.machineDecompose x.issuer x.client x.q₂ x.binds x.ν
      a.nonce a.mult a.slots x.q₁ (by intro pk; convert a.phase₁ pk using 1; funext u; rcases u with (i|u)|v <;> rfl) (by intro st n; convert a.phase₂ st n using 1; funext u; cases u <;> rfl)

theorem coupled (a : x.Admissible) (t : ℕ) (pos : 0 < t) :
    x.residual ≤ x.capped t + ((1+x.post : ℕ) : ℝ≥0∞) / t := by
  simpa only [capped,residual,post,Nat.cast_add,Nat.cast_mul,Nat.cast_one] using
    x.pair.machineResidual_le x.issuer x.client x.q₂ t a.mult pos x.binds a.sound x.q₁ (by intro pk; convert a.phase₁ pk using 1; funext u; rcases u with (i|u)|v <;> rfl)

end StatefulMember

/-- This conclusion refers to the original unbounded extractor. No one
fixed polynomial cutoff is claimed to preserve negligible error. -/
theorem machineRecovery_negligible (X : ℕ → StatefulMember) (ok : ∀ n, (X n).Admissible)
    (pre : Cslib.PolynomiallyBounded (fun n => (X n).pre))
    (post : Cslib.PolynomiallyBounded (fun n => (X n).post))
    (nonce : ∀ᶠ n in atTop, 2^n ≤ (X n).nonceCount)
    (answer : ∀ᶠ n in atTop, 0 < (X n).answerCount ∧
      (X n).ℓ * 2^n ≤ (X n).answerCount)
    (bounded : ∀ T : ℕ → ℕ, (∀ n, 0 < T n) → Cslib.PolynomiallyBounded T →
      negligible (fun n => (X n).capped (T n))) :
    negligible (fun n => (X n).failure) := by
  have runs : Cslib.PolynomiallyBounded (fun n => 1 + (X n).post) := by
    obtain ⟨c,k,h⟩ := Cslib.polynomiallyBounded_iff_le.mp post
    refine Cslib.polynomiallyBounded_iff_le.mpr ⟨1+c,k,fun n => ?_⟩
    rw [add_mul,one_mul]
    exact Nat.add_le_add (by exact Nat.one_le_pow _ _ (by omega)) (h n)
  have miss := negligible_of_polynomial_cutoffs
    (Q := fun n => 1 + (X n).post) (uncapped := fun n => (X n).residual)
    (capped := fun n => (X n).capped) (fun n => by omega) runs
    (fun n => (X n).coupled (ok n)) bounded
  exact pairLoss_negligible (pre := fun n => (X n).pre) (post := fun n => (X n).post)
    (incompatible := fun n => (X n).ℓ) (nonceCount := fun n => (X n).nonceCount)
    (answerCount := fun n => (X n).answerCount)
    (Eventually.of_forall fun n => (X n).decompose (ok n)) pre post nonce answer miss

end Socket.Credential
