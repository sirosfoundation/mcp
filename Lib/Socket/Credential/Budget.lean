-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.IssuerTrial
import Socket.Proofs.ZK.Entry

/-! # Issuer-call budget of the two public reductions

Phase one can refuse inadmissible requests locally. The nonce draw and
all complete phase-two runs are private computations for this budget.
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


theorem coin_free {B : Type} (P : ProbComp B) :
    IsQueryBoundP (liftComp P (unifSpec + Issuance.Send F R₁ R₂ L))
      (fun q => q.isRight = true) 0 :=
  (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
    (isQueryBoundP_liftComp_zero (H := Fin L → F) (Chal := Option (R₁ × R₂)) P)

omit [DecidableEq Chal] [Inhabited Chal] [Fintype Chal] in
theorem forward_budget {B : Type} (P : OracleComp (Phase1Spec H Chal R₂ R₁ Msg L) B)
    (n : ℕ) (h : IsQueryBoundP P (fun q => q.isRight = true) n) (σ : Cache H Chal) :
    IsQueryBoundP ((simulateQ (Issuance.forward X.frame.enc X.frame.admits) P).run σ)
      (fun q => q.isRight = true) n := by
  classical
  induction P using OracleComp.inductionOn generalizing n σ with
  | pure _ => simp
  | query_bind t f ih =>
    rw [isQueryBoundP_query_bind_iff] at h
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with t | M
    · change IsQueryBoundP ((liftComp ((roImpl t).run σ) (unifSpec + Issuance.Send F R₁ R₂ L)) >>= _) _ _
      have g : 0 + n = n := Nat.zero_add _
      refine (isQueryBoundP_bind (n := 0) (m := n) (coin_free _) ?_).mono g.le
      rintro ⟨u,σ'⟩ _
      exact ih u n (by simpa using h.2 u) σ'
    · have hn : 0 < n := by simpa using h.1
      by_cases admitted : X.frame.admits M
      · simp only [Issuance.forward, ite_eq_left admitted, StateT.run, bind_assoc, pure_bind]
        rw [isQueryBoundP_query_bind_iff]
        refine ⟨Or.inr hn,fun u => ?_⟩
        exact ih u (n-1) (by simpa using h.2 u) σ
      · simp only [Issuance.forward, ite_eq_right admitted, StateT.run, pure_bind]
        exact (ih none (n-1) (by simpa using h.2 none) σ).mono (Nat.sub_le n 1)

theorem forwarded_budget (pk : I.Public) (s : ℕ)
    (h : IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) :
    IsQueryBoundP (X.forwarded A q₂ pk) (fun q => q.isRight = true) s := by
  unfold forwarded
  refine isQueryBoundP_bind (n := s) (m := 0) (X.forward_budget _ s h _) ?_
  rintro ⟨st,σ⟩ _
  exact isQueryBoundP_bind (n := 0) (m := 0) (coin_free _)
    (fun _ _ => coin_free _)

theorem issuer_calls (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) (pk : I.Public) :
    IsQueryBoundP (X.forger A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP (X.reporter A q₂ pk) (fun q => q.isRight = true) s := by
  simp only [forger,reporter,publicMap,isQueryBoundP_map_iff]
  exact ⟨X.forwarded_budget A q₂ pk s (hs pk),X.forwarded_budget A q₂ pk s (hs pk)⟩

end Socket.Credential.Pair
