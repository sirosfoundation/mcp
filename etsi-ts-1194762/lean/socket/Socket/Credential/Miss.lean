-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Alternatives

/-! # A bound for compatible returns without their own successful record

The issuer games are oracle games. The remaining three reductions simulate
their own issuer and run the same recovery once. They have no external
signing queries. The position and nonce tests are performed on the
original output inside each compatible return.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)


variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]

noncomputable def relater :=
  (fun z => X.conflictOut z.1.2.2.2) <$> X.recovery J A q₂

noncomputable def collider :=
  (fun z => collOut X.frame.enc X.frame.disclosed z.1.2.1 z.1.2.2.2) <$> X.recovery J A q₂

noncomputable def plugReporter (p : Fin P) :=
  (fun z => X.pluginOut p z.1.2.2.2) <$> X.recovery J A q₂

noncomputable def pedAdv (pg : PedGens G) (r : ProbComp (Option ((F × F) × (F × F)))) : ℝ≥0∞ :=
  Pr{let x ← r}[∃ a c, x = some (a,c) ∧ PedRel pg a c]

noncomputable def encAdv (enc : Msg → F) (r : ProbComp (Msg × Msg)) : ℝ≥0∞ :=
  Pr{let x ← r}[x.1 ≠ x.2 ∧ enc x.1 = enc x.2]

noncomputable def plugAdv (p : Fin P)
    (r : ProbComp (Option (X.frame.Statement p × (X.frame.meaning p).Brk))) : ℝ≥0∞ :=
  Pr{let x ← r}[∃ s b, x = some (s,b) ∧ (X.frame.meaning p).breaks s b]

noncomputable def reductions : ℝ≥0∞ :=
  forgeAdv J (X.forger A q₂) + failAdv J (X.reporter A q₂) +
    pedAdv X.frame.pg (X.relater J A q₂) + encAdv X.frame.enc (X.collider J A q₂) +
    ∑ p, X.plugAdv p (X.plugReporter J A q₂ p)

def Miss (binds : ∀ i, Stmt i → Nonce → Prop)
    (z : I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) : Prop :=
  X.Candidate binds (fun _ => True) z.1 z.2.2.1 z.2.2.2 ∧
  ¬ X.HasRecord z.1 z.2.1 z.2.2.2

theorem miss_le (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← X.recovery J A q₂}[X.Miss binds z.1] ≤ X.reductions J A q₂ := by
  rw [reductions, forgeAdv_eq, failAdv_eq]
  simp only [pedAdv, encAdv, plugAdv, relater, collider, plugReporter, prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun z =>
    let k := z.1.1
    let log := z.1.2.1
    let r := z.1.2.2.2
    IsForgery I k (X.authOut r) (log.map fun M => X.frame.enc ∘ M) ∨
    IsFailure I k (X.failOut r) ∨ X.ConflictWin r ∨
    ((collOut X.frame.enc X.frame.disclosed log r).1 ≠
       (collOut X.frame.enc X.frame.disclosed log r).2 ∧
     X.frame.enc (collOut X.frame.enc X.frame.disclosed log r).1 =
       X.frame.enc (collOut X.frame.enc X.frame.disclosed log r).2) ∨
    ∃ p, X.PluginWin p r) fun z hz hm => ?_).trans ?_
  · have issued := X.recovery_log J A q₂ q₁ hq₁ hz
    exact X.alternatives binds sound _ _ (fun M h => (issued M h).1) _ _ _ hm.1 hm.2
  · rw [add_assoc, add_assoc, add_assoc]
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

end Socket.Credential.Pair
