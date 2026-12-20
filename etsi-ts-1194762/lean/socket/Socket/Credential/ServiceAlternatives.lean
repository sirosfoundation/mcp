-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServiceLoss
import Socket.Credential.FamilyOnline

/-! # Split directly on the entitled rows

For injective encoding and an authentication scheme without local failure
outputs, the only credential term is a valid authentication absent from
the entitled rows. This step precedes the signature reduction. Both the
opening comparison and each predicate exception use the real service. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair.Service
open Star FirstAccepting Rewinding

variable {F G Msg H Chal Out B : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ T : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L)
  (Q : ProbComp (I.Key × B × A.St × Cache H Chal × List (Fin L → Msg))) (q₂ : ℕ)

noncomputable def authentication : ℝ≥0∞ :=
  Pr{let z ← outputs X A Q q₂}[
    IsForgery I z.1.1 (X.authOut z.1.2.2.2) (z.1.2.1.map fun m => X.frame.enc ∘ m)]

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
  [DecidableEq F] [DecidableEq G]

noncomputable def localLoss : ℝ≥0∞ :=
  pedAdv X.frame.pg ((fun z => X.scanPedersen z.1.2.2.2) <$> outputs X A Q q₂) +
    ∑ p, X.plugAdv p ((fun z => X.pluginOut p z.1.2.2.2) <$> outputs X A Q q₂)

theorem split (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (injective : Function.Injective X.frame.enc)
    (total : ∀ k d b, ¬ I.failed k d b)
    (admission : ∀ z ∈ support Q, ∀ m ∈ z.2.2.2.2, X.frame.admits m) :
    Pr{let z ← outputs X A Q q₂}[X.Miss binds z.1] ≤
      authentication X A Q q₂ + localLoss X A Q q₂ := by
  simp only [authentication,localLoss,pedAdv,plugAdv,prEvent_map]
  refine (prEvent_mono_of_support _ _ (fun z =>
    let k := z.1.1
    let log := z.1.2.1
    let r := z.1.2.2.2
    IsForgery I k (X.authOut r) (log.map fun m => X.frame.enc ∘ m) ∨
    (∃ a b, X.scanPedersen r = some (a,b) ∧ PedRel X.frame.pg a b) ∨
    ∃ p, X.PluginWin p r) fun z hz hm => ?_).trans ?_
  · have adm : ∀ m ∈ z.1.2.1, X.frame.admits m := by
      simp only [outputs,mem_support_bind_iff,support_map] at hz
      obtain ⟨⟨k,b,st,σ,log⟩,hq,_,_,_,_,rfl⟩ := hz
      exact admission _ hq
    rcases X.alternatives binds sound _ _ adm _ _ _ hm.1 hm.2 with
      ok | ⟨b,_,h⟩ | ped | ⟨ne,eq⟩ | localBad
    · exact .inl ok
    · exact (total _ _ b h).elim
    · exact .inr (.inl ((X.scanPedersen_win _).mpr ped))
    · exact (ne (injective eq)).elim
    · exact .inr (.inr localBad)
  · refine (prEvent_or_le _ _ _).trans (add_le_add le_rfl ?_)
    exact (prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_exists_le _ _))

variable [Fintype Nonce] (J : FreshSigner I R₁ R₂ T)

theorem recovery (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (core : Blocks.PairCore X) (family : Blocks.MemberChecks X) (wiring : Blocks.Wiring X)
    (injective : Function.Injective X.frame.enc) (total : ∀ k d b, ¬ I.failed k d b)
    (issued : ∀ z ∈ support Q, ∀ m ∈ z.2.2.2.2, ReplayRecord.Issued X J z.1 m)
    (q : ℕ) (size : ∀ z ∈ support Q, CacheSize z.2.2.2.1 q)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    Pr{let z ← keep X A Q q₂}[X.Accepted binds z.1.2.1 ∧
      ¬ (X.PublicExplanation R z.1.2 ∧ ReplayRecord.Recovered X J R z.1.2)] ≤
      (q * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal +
        (authentication X A Q q₂ + localLoss X A Q q₂) := by
  have sound := Blocks.install X core family wiring
  refine le_trans (prEvent_mono_of_support _ _ _ ?_)
    ((decompose X A Q q₂ binds ν hν hd hκ q size hq₂).trans
      (add_le_add le_rfl (split X A Q q₂ binds sound injective total
        (fun z hz m mem => (issued z hz m mem).1))))
  rintro z hz ⟨acc,bad⟩
  refine ⟨acc,fun cert => bad ?_⟩
  have ok := X.certified_explains R sound impl shape binds cert
  refine ⟨ok,ReplayRecord.of_explanation X J R binds sound acc ?_ ok⟩
  simp only [keep,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨k,b,st,σ,log⟩,hq,_,_,_,_,rfl⟩ := hz
  exact issued _ hq

end Socket.Credential.Pair.Service
