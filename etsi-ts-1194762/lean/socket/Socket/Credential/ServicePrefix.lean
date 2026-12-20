-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServiceAlternatives

/-! # Close entitled issuance before the service starts

Only the state and oracle table are consumed by the new service.
Append its history to the scorer's observations without changing any
entitled row. The real service may separately enroll its own holder.
The public client receives no such signing facility. -/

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
  (J : FreshSigner I R₁ R₂ T)
  (real : I.Key → A.St → Cache H Chal → ProbComp (B × A.St × Cache H Chal))
  (ideal : I.Public → A.St → Cache H Chal → ProbComp (A.St × Cache H Chal))
  (q₂ : ℕ)

noncomputable def start :
    ProbComp (I.Key × B × A.St × Cache H Chal × List (Fin L → Msg)) := do
  let (k,st,t,log) ← X.onlineStart J A
  (fun r => (k,r.1,r.2.1,r.2.2,log)) <$> real k st t

local notation "Q" => start X A J real

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Nonce] in
theorem issued {z} (hz : z ∈ support (Q)) :
    ∀ m ∈ z.2.2.2.2, ReplayRecord.Issued X J z.1 m := by
  simp only [start,onlineStart,mem_support_bind_iff,support_map,support_pure,
    Set.mem_singleton_iff] at hz
  obtain ⟨_,⟨k,_,⟨st,t,log⟩,hp,rfl⟩,⟨b,v,σ⟩,_,rfl⟩ := hz
  exact ReplayRecord.logged X J k (A.phase1 (I.pk k)) (fun _ => none) [] (by simp)
    (z := (st,t,log)) hp

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (q₁ : ℕ) (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Nonce] in
include hs hq₁ in
theorem initial_size {z} (hz : z ∈ support (X.onlineStart J A)) :
    CacheSize z.2.2.1 q₁ := by
  rw [← support_eq_of_evalDistEq (X.onlineStart_law J A s hs)] at hz
  exact (X.machineStart_support (J.install s) A q₁ hq₁ hz).1

omit [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Nonce] in
include hs hq₁ in
theorem final_size (q : ℕ)
    (growth : ∀ k st t, CacheSize t q₁ → ∀ r ∈ support (real k st t), CacheSize r.2.2 q)
    {z} (hz : z ∈ support (Q)) : CacheSize z.2.2.2.1 q := by
  simp only [start,mem_support_bind_iff,support_map] at hz
  obtain ⟨⟨k,st,t,log⟩,hp,⟨b,v,σ⟩,hr,rfl⟩ := hz
  exact growth k st t (initial_size X A J s hs q₁ hq₁ hp) _ hr

/-- Include the run count before projecting just the candidate. -/
noncomputable def late (r : A.St × Cache H Chal) :
    ProbComp (Option ((Fin L → F) × I.Auth) × ℕ) := do
  let n ← $ᵗ Nonce
  (fun z => (X.authOut z.1,z.2)) <$>
    FirstAccepting.extract S X.slots q₂ (phase2Prover A r.1 r.2 n)

noncomputable def send (pk : I.Public) :=
  X.cutClient A (fun pk st t => Prod.fst <$> (ideal pk st t >>= late X A q₂)) pk

include hs in
theorem send_calls (pk : I.Public) :
    IsQueryBoundP (send X A ideal q₂ pk) (fun q => q.isRight = true) s :=
  X.cut_calls A _ s hs pk

/-- Projection of the real run at the signature interface, including
the entitled log held privately by the challenger. -/
noncomputable def scored : ProbComp (I.Key × Option ((Fin L → F) × I.Auth) × List (Fin L → F)) := do
  let (k,st,t,log) ← X.onlineStart J A
  (fun z => (k,z.1,log.map fun m => X.frame.enc ∘ m)) <$>
    ((Prod.snd <$> real k st t) >>= late X A q₂)

theorem projection :
    (fun z => (z.1.1,X.authOut z.1.2.2.2,z.1.2.1.map fun m => X.frame.enc ∘ m)) <$>
      outputs X A (Q) q₂ = scored X A J real q₂ := by
  simp only [outputs,start,scored,late,map_bind,bind_assoc,bind_map_left,Functor.map_map]

end Socket.Credential.Pair.Service
