-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedReports

/-! # Charging the missed record in the actual mixed experiment

Two issuer clients have independent access to a fresh signing oracle.
The other reductions simulate their own key and issuance before running
the same extraction and testing the finite reports. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star

variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
variable {Nonce R₁ R₂ T : Type}
variable (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

variable [DecidableEq H] [SampleableType Chal] [DecidableEq Chal] [Fintype Chal]
    [Inhabited Chal] [SampleableType Nonce]

theorem onlineRecovery_log (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (X.onlineRecovery J A q₂)) :
    ∀ m ∈ z.1.2.1, X.Issued J z.1.1 m := by
  simp only [onlineRecovery,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨k,st,σ,log⟩,hs,n,_,r,_,rfl⟩ := hz
  exact (X.onlineStart_support J A q₁ hq₁ hs).2

noncomputable def plugAdv (p : Fin P)
    (r : ProbComp (Option (X.frame.Statement p × (X.frame.meaning p).Brk))) : ℝ≥0∞ :=
  Pr{let x ← r}[∃ s b, x = some (s,b) ∧ (X.frame.meaning p).breaks s b]

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
    [DecidableEq F] [DecidableEq G] [DecidableEq Msg]

noncomputable def onlineScans : ℝ≥0∞ :=
  Pair.onlineForge J (X.forger A q₂) + Pair.onlineFail J (X.reporter A q₂) +
    Pair.pedAdv X.frame.pg ((fun z => X.scanPedersen z.1.2.2.2) <$> X.onlineRecovery J A q₂) +
    Pair.encAdv X.frame.enc ((fun z => X.scanEncoding z.1.2.1 z.1.2.2.2) <$> X.onlineRecovery J A q₂) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> X.onlineRecovery J A q₂)

/-- Once actual compatible witnesses are returned, an unexplained same-run
candidate is charged only to explicit clients. The cost of reaching a
candidate belongs to the replay analysis. -/
theorem miss_le (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁) :
    Pr{let z ← X.onlineRecovery J A q₂}[
      X.Candidate binds z.1.1 z.1.2.2.1 z.1.2.2.2 ∧ ¬ X.HasRecord z.1.1 z.1.2.1 z.1.2.2.2] ≤
      X.onlineScans J A q₂ := by
  rw [onlineScans, X.forge_eq J A q₂ s hs, X.fail_eq J A q₂ s hs]
  simp only [Pair.pedAdv, Pair.encAdv, plugAdv, prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun z =>
    let k := z.1.1
    let log := z.1.2.1
    let r := z.1.2.2.2
    Pair.IsForgery I k (X.authOut r) (log.map fun m => X.frame.enc ∘ m) ∨
    Pair.IsFailure I k (X.failOut r) ∨ X.ConflictWin r ∨
    X.EncWin (X.scanEncoding log r) ∨ ∃ p, X.PluginWin p r) fun z hz hm => ?_).trans ?_
  · have issued := X.onlineRecovery_log J A q₂ q₁ hq₁ hz
    exact X.alternatives binds sound _ _ (fun m h => (issued m h).1) _ _ hm.1 hm.2
  · rw [add_assoc, add_assoc, add_assoc]
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

end Socket.Credential.Mixed
