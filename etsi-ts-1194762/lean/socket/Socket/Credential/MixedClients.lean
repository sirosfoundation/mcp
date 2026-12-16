-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedOnline
import Socket.Credential.OnlineReductions

/-! # Public clients in the actual signing game

The clients simulate the logical oracle themselves. Only admitted signing
requests reach the external issuer. The encoded challenger log stays
private. Only the challenger's scoring predicate sees the issuer key. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star

variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
variable {Nonce R₁ R₂ T : Type}
variable (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

def authOut : X.Ext → Option ((Fin L → F) × I.Auth)
  | some (o,π) => match X.core o (π 0) with
    | .inl v => some (v.values,v.witness)
    | .inr _ => none
  | none => none

def failOut : X.Ext → Option I.Failure
  | some (o,π) => match X.core o (π 0) with
    | .inl _ => none
    | .inr b => some b
  | none => none

variable [DecidableEq H] [SampleableType Chal] [DecidableEq Chal] [Fintype Chal]
    [Inhabited Chal] [SampleableType Nonce]

noncomputable def forwarded (pk : I.Public) :
    OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) X.Ext := do
  let (st, σ) ← (simulateQ (Issuance.forward X.frame.enc X.frame.admits)
    (A.phase1 pk)).run (fun _ => none)
  let n ← liftComp ($ᵗ Nonce) (unifSpec + Issuance.Send F R₁ R₂ L)
  liftComp (Prod.fst <$> Rewinding.fixedTape.attempt (posRun S (phase2Prover A st σ n) q₂)
    (treeExtractor S X.layout q₂)) (unifSpec + Issuance.Send F R₁ R₂ L)

noncomputable def publicMap {W : Type} (report : X.Ext → W) (pk : I.Public) :=
  report <$> X.forwarded A q₂ pk

noncomputable def forger := X.publicMap A q₂ X.authOut
noncomputable def reporter := X.publicMap A q₂ X.failOut

omit [DecidableEq Chal] [Inhabited Chal] [Fintype Chal] in
theorem forward_budget {B : Type} (p : OracleComp (Phase1Spec H Chal R₂ R₁ Msg L) B)
    (n : ℕ) (h : IsQueryBoundP p (fun q => q.isRight = true) n) (σ : Cache H Chal) :
    IsQueryBoundP ((simulateQ (Issuance.forward X.frame.enc X.frame.admits) p).run σ)
      (fun q => q.isRight = true) n := by
  classical
  induction p using OracleComp.inductionOn generalizing n σ with
  | pure _ => simp
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    rcases t with t | m
    · change IsQueryBoundP ((liftComp ((roImpl t).run σ) (unifSpec + Issuance.Send F R₁ R₂ L)) >>= _) _ _
      refine (isQueryBoundP_bind (n := 0) (m := n) (Pair.coin_free _) ?_).mono (Nat.zero_add n).le
      rintro ⟨u,σ'⟩ _
      exact ih u n (by simpa using h.2 u) σ'
    · have hn : 0 < n := by simpa using h.1
      by_cases admitted : X.frame.admits m
      · simp only [Issuance.forward,ite_eq_left admitted,StateT.run,bind_assoc,pure_bind]
        rw [isQueryBoundP_query_bind_iff]
        exact ⟨Or.inr hn,fun u => ih u (n-1) (by simpa using h.2 u) σ⟩
      · simp only [Issuance.forward,ite_eq_right admitted,StateT.run,pure_bind]
        exact (ih none (n-1) (by simpa using h.2 none) σ).mono (Nat.sub_le n 1)

theorem forwarded_budget (pk : I.Public) (s : ℕ)
    (h : IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) :
    IsQueryBoundP (X.forwarded A q₂ pk) (fun q => q.isRight = true) s := by
  unfold forwarded
  refine isQueryBoundP_bind (n := s) (m := 0) (X.forward_budget _ s h _) ?_
  rintro ⟨st,σ⟩ _
  exact isQueryBoundP_bind (n := 0) (m := 0) (Pair.coin_free _)
    (fun _ _ => Pair.coin_free _)

variable (s : ℕ) (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
include hs

theorem issuer_calls (pk : I.Public) :
    IsQueryBoundP (X.forger A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP (X.reporter A q₂ pk) (fun q => q.isRight = true) s := by
  simp only [forger,reporter,publicMap,isQueryBoundP_map_iff]
  exact ⟨X.forwarded_budget A q₂ pk s (hs pk),X.forwarded_budget A q₂ pk s (hs pk)⟩

/-- The challenger samples the key and all issuer draws. The joint law
includes the exact sequence of vectors accepted by that challenger. -/
theorem publicMap_law {W : Type} (report : X.Ext → W) :
    Pair.onlineTrial J (X.publicMap A q₂ report) =ᵈ
      (fun z => (z.1.1, report z.1.2.2.2, z.1.2.1.map fun m => X.frame.enc ∘ m)) <$>
        X.onlineRecovery J A q₂ := by
  have bound : ∀ pk, IsQueryBoundP (X.publicMap A q₂ report pk) (fun q => q.isRight = true) s := by
    intro pk
    rw [publicMap,isQueryBoundP_map_iff]
    exact X.forwarded_budget A q₂ pk s (hs pk)
  refine (Pair.onlineTrial_law J s _ bound).symm.trans ?_
  simp only [Pair.machineTrial,onlineRecovery,onlineStart,map_bind,bind_assoc,pure_bind,Functor.map_map]
  refine EvalDistEq.bind EvalDistEq.rfl fun k => ?_
  let finish (st : A.St) (σ : Cache H Chal) (log : List (Fin L → Msg)) := do
    let n ← $ᵗ Nonce
    (fun r : X.Ext × ℕ => (k,report r.1,log.map fun m => X.frame.enc ∘ m)) <$>
      Rewinding.fixedTape.attempt (posRun S (phase2Prover A st σ n) q₂)
        (treeExtractor S X.layout q₂)
  refine EvalDistEq.trans ?_ (J.onlinePhase_law k X.frame.enc X.frame.admits s
    (A.phase1 (I.pk k)) s (hs _) (fun _ => none) [] finish)
  refine EvalDistEq.bind EvalDistEq.rfl fun t => ?_
  have h := (J.install s).phaseWorld k X.frame.enc X.frame.admits (A.phase1 (I.pk k)) (fun _ => none) t []
  simp only [List.map_nil] at h
  simp only [publicMap,forwarded,simulateQ_map,StateT.run_map,simulateQ_bind,StateT.run_bind,h,
    bind_map_left,map_bind]
  refine EvalDistEq.bind EvalDistEq.rfl fun ⟨st,σ,last,log⟩ => ?_
  simp only [finish,Machine.signImpl_liftComp, bind_map_left, Functor.map_map]
  exact EvalDistEq.rfl

theorem forge_eq :
    Pair.onlineForge J (X.forger A q₂) =
      Pr{let z ← X.onlineRecovery J A q₂}[
        Pair.IsForgery I z.1.1 (X.authOut z.1.2.2.2) (z.1.2.1.map fun m => X.frame.enc ∘ m)] := by
  rw [Pair.onlineForge,forger,(X.publicMap_law J A q₂ s hs X.authOut).prEvent_eq,prEvent_map]

theorem fail_eq :
    Pair.onlineFail J (X.reporter A q₂) =
      Pr{let z ← X.onlineRecovery J A q₂}[Pair.IsFailure I z.1.1 (X.failOut z.1.2.2.2)] := by
  rw [Pair.onlineFail,reporter,(X.publicMap_law J A q₂ s hs X.failOut).prEvent_eq,prEvent_map]

end Socket.Credential.Mixed
