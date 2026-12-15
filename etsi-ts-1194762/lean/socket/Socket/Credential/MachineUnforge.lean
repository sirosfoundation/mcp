-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MachineCapped
import Socket.Credential.JointPublic

/-! # The unmodified original win event under a private signer machine -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Machine I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg] [Fintype Nonce]


omit [Inhabited Msg] [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal]
  [SampleableType Chal] [SampleableType Nonce] [Fintype Nonce] in
theorem certified_record (binds : ∀ i, Stmt i → Nonce → Prop) {z}
    (h : X.Certified binds z) :
    ∃ M ∈ z.1.2.1, X.frame.Satisfies M z.1.2.2.2.1 := by
  obtain ⟨_,⟨o,π,hπ,_,M,_,_,mem,_,sat,_⟩,same⟩ := h
  exact ⟨M,mem,by rw [same o π hπ]; exact sat⟩

omit [Inhabited Msg] [DecidableEq H] [Fintype Chal] [Inhabited Chal]
  [SampleableType Chal] [SampleableType Nonce] [Fintype Nonce] in
theorem win_implies_miss (binds : ∀ i, Stmt i → Nonce → Prop) {z}
    (h : X.Win binds z.1) :
    X.Accepted binds z.1 ∧ ¬ X.Certified binds z :=
  ⟨⟨h.1,h.2.1,h.2.2.1⟩,fun expl => h.2.2.2 (X.certified_record binds expl)⟩

theorem machineUnforge (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.machineOriginal J A}[X.Win binds z] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.machineReductions J A q₂ := by
  obtain ⟨marginal,fail,_⟩ := X.machineJointRecovery J A q₂ binds ν hν hd hκ sound q₁ hq₁ hq₂
  rw [← marginal.prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (fun z hz => X.win_implies_miss binds (z := z.1) hz)).trans fail

theorem machineUnforgeCapped (n : ℕ) (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.machineOriginal J A}[X.Win binds z] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + (X.machineLimitedTerms J A q₂ (n+1) +
          (1 + (d * (q₂ + (P + 1)) : ℝ≥0∞)) / ((n+1 : ℕ) : ℝ≥0∞)) := by
  obtain ⟨marginal,fail,_⟩ := X.machineJointCapped J A q₂ n binds ν hν hd hκ sound q₁ hq₁ hq₂
  rw [← marginal.prEvent_eq,prEvent_map]
  exact (prEvent_mono _ _ _ (fun z hz => X.win_implies_miss binds (z := z.1) hz)).trans fail

end Socket.Credential.Pair
