-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedOrdered

/-! # Installing the mixed contract at an ordered verifier

The fixed-function check is separate from authentication, local soundness
and replay. The stronger extraction event uses the actual challenge row.
The ordered observation transfers the positive verdict on the submission.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star OracleObservation

variable {ι Front H Chal Out : Type} {Reply : ι → Type} {M : ℕ}
    {Stmt Proof Commit : Fin M → Type}
    {S : StarSetting M Stmt Proof Commit H Chal Out}
    (V : Ordered.Observer Front Reply H Chal) (read : Out → Option (Ordered.Packet Front Reply))

variable {F G Msg Nonce R₁ R₂ T : Type} {L P : ℕ} {I : Scheme F L}
    [DecidableEq H] [SampleableType Chal] [SampleableType Nonce]
    (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)
    (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)

variable [DecidableEq Chal] [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
    [DecidableEq F] [DecidableEq G] [DecidableEq Msg]
    [Fintype Chal] [Inhabited Chal] [Fintype Nonce]
    (R : X.frame.PublicRelation) (binds : ∀ i, Stmt i → Nonce → Prop)
    (q₁ q₂ s : ℕ) (ν : Fin M → ℕ)

theorem install (align : Aligned S V read)
    (impl : ∀ k, X.frame.Implements R k)
    (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (hν : NonceBoundT binds ν)
    {ℓ : ℕ} (consistent : ∀ t, (X.layout.proof t).Consistent S)
    (bounded : ∀ t, (X.layout.proof t).Bounded ℓ)
    (sound : X.Sound)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    X.Contract J A R binds q₁ q₂ s ν ∧
    ∀ test : I.Public → Nonce → Out → Prop,
    Pr{let z ← orderedRun V read X J A}[
      positive z.2.2.2.2 = true ∧ X.frame.pkOf z.2.2.2.1 = I.pk z.1 ∧
        (∀ i, binds i (S.stmt i z.2.2.2.1) z.2.2.1) ∧ test (I.pk z.1) z.2.2.1 z.2.2.2.1 ∧
        ¬ ∃ u m, X.Explains J R (z.1,z.2.1,z.2.2.1,z.2.2.2.1,fun _ => default) u m] ≤
      X.loss J A q₁ q₂ ν := by
  have contract : X.Contract J A R binds q₁ q₂ s ν := by
    refine X.recover J A R binds q₁ q₂ s ν impl shape hν consistent bounded sound hs ?_ ?_
    · intro pk
      exact (isQueryBoundP_congr_pred (by rintro ((_ | _) | _) <;> simp)).mp (hq₁ pk)
    · intro st n
      exact (isQueryBoundP_congr_pred (by rintro (_ | _) <;> simp)).mp (hq₂ st n)
  exact ⟨contract, ordered_unsupported V read X J A R binds q₁ q₂ s ν align contract⟩

end Socket.Credential.Mixed
