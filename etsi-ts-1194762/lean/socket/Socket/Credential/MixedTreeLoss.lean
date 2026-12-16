-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedRetained

/-! # The mixed evidence miss on the same accepted run

First restrict only by the public key and nonce condition on the output.
On a prefix with no nonce hit the original's challenge vector agrees with
the positional answers. This permits subtracting actual successful returns.
Tests on the verifier answers can be applied after this joint argument. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star

variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

local notation "Base" => I.Key × List (Fin L → Msg) × Nonce × Out × (Fin M → Chal)

def Accepted (binds : ∀ i, Stmt i → Nonce → Prop) (z : Base) : Prop :=
  S.accepts z.2.2.2.1 z.2.2.2.2 = true ∧ X.frame.pkOf z.2.2.2.1 = I.pk z.1 ∧
  ∀ i, binds i (S.stmt i z.2.2.2.1) z.2.2.1

def Compatible (binds : ∀ i, Stmt i → Nonce → Prop) (z : (Base) × X.Ext) : Prop :=
  X.Candidate binds z.1.1 z.1.2.2.1 z.2

private theorem missing {α : Type} (run : ProbComp α) (accept valid checked : α → Prop)
    {loss : ℝ≥0∞}
    (h : Pr{let z ← run}[accept z] ≤ loss + Pr{let z ← run}[checked z])
    (sound : ∀ z ∈ support run, checked z → accept z ∧ valid z) :
    Pr{let z ← run}[accept z ∧ ¬ valid z] ≤ loss := by
  have success := prEvent_mono_of_support run checked (fun z => accept z ∧ valid z) sound
  have finite : Pr{let z ← run}[accept z ∧ valid z] ≠ ⊤ := prEvent_ne_top _
  refine (ENNReal.add_le_add_iff_left finite).mp ?_
  rw [← prEvent_eq_prEvent_and_add_prEvent_and_not run accept valid, add_comm]
  exact h.trans (add_le_add le_rfl success)


private theorem average {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β)
    (g : α → ProbComp γ) (p : β → Prop) (q : γ → Prop)
    (c : ℝ≥0∞) (h : ∀ a ∈ support mx,
      Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + c) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + c := by
  simpa using prEvent_bind_le_add3 mx f g g p q (fun _ => False) c
    (fun a ha => by simpa using h a ha)

omit [SampleableType Nonce] in
open Classical in
theorem phase2_missing (binds : ∀ i, Stmt i → Nonce → Prop)
    {ℓ : ℕ} (consistent : ∀ t, (X.layout.proof t).Consistent S)
    (bounded : ∀ t, (X.layout.proof t).Bounded ℓ)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂)
    (k : I.Key) (log : List (Fin L → Msg)) (st : A.St) (σ : Cache H Chal) (n : Nonce) :
    Pr{let r ← TreeTrace.replay S X.layout q₂ (phase2Prover A st σ n)}[
      X.Accepted binds (k,log,n,Trace.fromLive σ S r.1.1) ∧ ¬ X.Candidate binds k n r.1.2] ≤
      Pr{let b ← (pure (decide (NonceHit S binds σ n)) : ProbComp Bool)}[b = true] +
        (q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) := by
  by_cases hit : NonceHit S binds σ n
  · exact (prEvent_le_one _).trans (by simp [hit])
  let W := fun o => X.frame.pkOf o = I.pk k ∧ ∀ i, binds i (S.stmt i o) n
  have clear (o : Out) (req : ∀ i, binds i (S.stmt i o) n) (i : Fin M) :
      σ (S.hashOf i o) = none := by
    by_contra bad
    exact hit ⟨i,_,Option.isSome_iff_ne_none.mpr bad,_,_,rfl,req i⟩
  let E := fun o ω => S.accepts o ω = true ∧ W o
  have fresh := game2_le_starVerifyRun (restrictS S W) σ (A.phase2 st n) E
    (fun o ω h => accepts_restrictT W o ω h)
  have sameGame : game2 (restrictS S W) σ (A.phase2 st n) = game2 S σ (A.phase2 st n) := rfl
  rw [sameGame] at fresh
  have hq := isQueryBoundP_cacheFirst σ (A.phase2 st n) q₂ (hq₂ st n)
  have ext := tsub_le_iff_right.mp (treeExtractionMW S X.layout consistent bounded W
    (phase2Prover A st σ n) q₂ hq)
  rw [add_comm _ ((q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) : ℝ≥0∞)] at ext
  have bound : Pr{let z ← game2 S σ (A.phase2 st n)}[E z.1 z.2] ≤
      ((q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal)) +
        Pr{let r ← Rewinding.fixedTape.attempt (posRun S (phase2Prover A st σ n) q₂) (treeExtractor S X.layout q₂)}[
          X.Candidate binds k n r.1] := by
    refine le_trans (prEvent_mono _ _ _ (fun z hz => ⟨hz,clear z.1 hz.2.2⟩))
      (fresh.trans (ext.trans (add_le_add le_rfl (prEvent_mono _ _ _ ?_))))
    rintro r ⟨o,π,out,ok,⟨pk,req⟩,good⟩
    exact ⟨o,π,out,ok,pk,req,good⟩
  rw [← (TreeTrace.original_law S X.layout σ (A.phase2 st n) q₂ hq).prEvent_eq,prEvent_map,
      ← TreeTrace.forget_law,prEvent_map] at bound
  simp [hit]
  refine missing _ _ _ _ bound ?_
  rintro r hr h
  refine ⟨?_,h⟩
  obtain ⟨o,π,hout,_,pk,req,_⟩ := h
  obtain ⟨same,ok⟩ := TreeTrace.same_original S X.layout q₂ _ hr hout
  have eq : Trace.fromLive σ S r.1.1 = (o,r.1.1.2) := by
    refine Prod.ext same ?_
    funext i
    simp [Trace.fromLive,Trace.adjust,same,clear o req]
  rw [eq]
  exact ⟨ok,pk,req⟩

theorem retained_missing [Fintype Nonce]
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin M → ℕ) (hν : NonceBoundT binds ν)
    {ℓ : ℕ} (consistent : ∀ t, (X.layout.proof t).Consistent S)
    (bounded : ∀ t, (X.layout.proof t).Bounded ℓ)
    (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← X.retained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.Compatible binds z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (q₂ + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) := by
  refine le_trans ?_ (add_le_add (X.prior_le J A binds ν hν q₁ hq₁) le_rfl)
  unfold retained prior
  refine average _ _ _ _ _ _ fun x _ => ?_
  obtain ⟨k,st,σ,log⟩ := x
  dsimp only
  refine average _ _ _ _ _ _ fun n _ => ?_
  rw [prEvent_map]
  exact X.phase2_missing A q₂ binds consistent bounded hq₂ k log st σ n

end Socket.Credential.Mixed
