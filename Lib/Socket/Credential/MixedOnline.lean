-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Mixed
import Socket.Credential.OnlineGame
import Socket.TreeExtractor

/-! # A mixed pair and tree experiment with fresh online signing

The challenge entries and the proofs have separate index sets.
A successful request adds its raw vector to the log. A refused
forwarded request consumes its draw without creating a record. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star

variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
variable {Nonce R₁ R₂ T : Type}
variable (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

abbrev Ext := Option (Out × ((t : Fin (P+1)) → (X.layout.proof t).Wit S))

def Candidate (binds : ∀ i, Stmt i → Nonce → Prop) (k : I.Key) (n : Nonce) (r : X.Ext) : Prop :=
  ∃ o π, r = some (o,π) ∧ S.ok o = true ∧ X.frame.pkOf o = I.pk k ∧
    (∀ i, binds i (S.stmt i o) n) ∧ ∀ t, (X.layout.proof t).Good S o (π t)

def HasRecord [Field F] [AddCommGroup G] [Module F G] (k : I.Key)
    (log : List (Fin L → Msg)) (r : X.Ext) : Prop :=
  ∃ o π, r = some (o,π) ∧ X.frame.Returned k o (X.core o (π 0)) (X.read o π) log

def Issued (k : I.Key) (m : Fin L → Msg) : Prop :=
  X.frame.admits m ∧ ∃ t ∈ support (J.draw k), ∃ reply,
    J.returns k t (X.frame.enc ∘ m) = some reply

variable [DecidableEq H] [SampleableType Chal]

noncomputable def onlineStart :=
  (do
    let k ← J.keyGen
    let (st, σ, log) ← (simulateQ (J.onlinePhase k X.frame.enc X.frame.admits)
      (A.phase1 (I.pk k))).run ((fun _ => none), [])
    pure (k, st, σ, log) : ProbComp (I.Key × A.St × Cache H Chal × List (Fin L → Msg)))

private theorem online_invariant (k : I.Key) {α : Type}
    (a : OracleComp (Phase1Spec H Chal R₂ R₁ Msg L) α)
    (n : ℕ) (bound : IsQueryBoundP a (· matches .inl (.inr _)) n)
    (σ : Cache H Chal) (log : List (Fin L → Msg)) (l₀ : List H)
    (hσ : ∀ h, (σ h).isSome → h ∈ l₀) (prior : ∀ m ∈ log, X.Issued J k m)
    {z} (hz : z ∈ support ((simulateQ (J.onlinePhase k X.frame.enc X.frame.admits) a).run
      (σ,log))) :
    CacheSize z.2.1 (l₀.length + n) ∧ ∀ m ∈ z.2.2, X.Issued J k m := by
  classical
  induction a using OracleComp.inductionOn generalizing n σ log l₀ with
  | pure _ =>
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst hz
    exact ⟨⟨l₀,by omega,hσ⟩,prior⟩
  | query_bind j f ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,mem_support_bind_iff] at hz
    obtain ⟨us,hs,hz⟩ := hz
    rcases j with (i | h) | m
    · simp only [FreshSigner.onlinePhase,StateT.run,mem_support_bind_iff] at hs
      obtain ⟨x,hx,hs⟩ := hs
      rw [support_pure,Set.mem_singleton_iff] at hs
      subst hs
      rw [show x.2 = σ from roImpl_coin_support i σ x hx] at hz
      exact ih x.1 n (by simpa using bound.2 x.1) σ log l₀ hσ prior hz
    · have hn : 0 < n := by simpa using bound.1
      simp only [FreshSigner.onlinePhase,StateT.run,mem_support_bind_iff] at hs
      obtain ⟨x,hx,hs⟩ := hs
      rw [support_pure,Set.mem_singleton_iff] at hs
      subst hs
      have step := roStep_support h σ x hx
      obtain ⟨⟨l,hl,cov⟩,signed⟩ := ih x.1 (n-1) (by simpa using bound.2 x.1) x.2 log (h :: l₀)
        (fun h' hh' => (step h' hh').elim (fun e => e ▸ List.mem_cons_self)
          (fun hh => List.mem_cons_of_mem _ (hσ h' hh))) prior hz
      exact ⟨⟨l,by simp only [List.length_cons] at hl; omega,cov⟩,signed⟩
    · have next := ih us.1 n (by simpa using bound.2 us.1)
      by_cases admitted : X.frame.admits m
      · simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_left admitted,
          mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hs
        obtain ⟨ticket,draw,rfl⟩ := hs
        refine next σ _ l₀ hσ ?_ hz
        intro u mem
        simp only [Machine.record] at mem
        split at mem
        · rcases List.mem_cons.mp mem with rfl | old
          · exact ⟨admitted,ticket,draw,Option.isSome_iff_exists.mp (by assumption)⟩
          · exact prior u old
        · exact prior u mem
      · simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_right admitted,
          support_pure,Set.mem_singleton_iff] at hs
        subst hs
        exact next σ log l₀ hσ prior hz

theorem onlineStart_support (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (X.onlineStart J A)) :
    CacheSize z.2.2.1 q₁ ∧ ∀ m ∈ z.2.2.2, X.Issued J z.1 m := by
  simp only [onlineStart,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨k,_,⟨st,σ,log⟩,h,rfl⟩ := hz
  simpa only [List.length_nil,zero_add] using X.online_invariant J k (A.phase1 (I.pk k)) q₁
    ((isQueryBoundP_congr_pred fun i => by rcases i with (_ | _) | _ <;> rfl).mp (hq₁ _))
    (fun _ => none) [] [] (by simp) (by simp) h

variable [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Nonce]

noncomputable def onlineRecovery :
    ProbComp ((I.Key × List (Fin L → Msg) × Nonce × X.Ext) × ℕ) := do
  let (k,st,σ,log) ← X.onlineStart J A
  let n ← $ᵗ Nonce
  (fun r => ((k,log,n,r.1),r.2)) <$>
    Rewinding.fixedTape.attempt (posRun S (phase2Prover A st σ n) q₂) (treeExtractor S X.layout q₂)

end Socket.Credential.Mixed
