-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiProgram
import Socket.Credential.ServiceAttribution

/-! Public delayed service. Hidden credentials, direct signing history and
the issuer key are absent. A discrepancy halts before any further calls. -/
namespace Socket.Credential.MultiUser.Tree
open OracleComp OracleSpec ENNReal
variable {M R Q Y A B : Type} {n : ℕ}

def delayed (sign : M → ProbComp (Option R)) (grant : M → ProbComp Bool)
    (mock : M → Q → ProbComp Y) (finish : A → List M → ProbComp B) :
    {a : Fin n → Option M} → Tree n M R Q Y A a → List M → ProbComp B
  | _, .done z, l => finish z l
  | _, .toss p k, l => p >>= fun x => delayed sign grant mock finish (k x) l
  | _, .issue m k, l => sign m >>= fun r => delayed sign grant mock finish (k r) (record m r l)
  | _, .enroll _ m _ yes no, l => grant m >>= fun b =>
      if b then delayed sign grant mock finish yes l else delayed sign grant mock finish no l
  | _, .show _ m _ q k, l => mock m q >>= fun y => delayed sign grant mock finish (k y) l
  | _, .reveal _ m _ z k, l => sign m >>= fun r =>
      match r with
      | none => finish z l
      | some x => delayed sign grant mock finish (k x) (m :: l)

variable {F R₁ R₂ : Type} {L : ℕ}
variable (grant : (Fin L → F) → ProbComp Bool) (mock : (Fin L → F) → Q → ProbComp Y)
    (finish : A → ProbComp B)

noncomputable def client : {a : Fin n → Option (Fin L → F)} →
    Tree n (Fin L → F) (R₁ × R₂) Q Y A a → OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) B
  | _, .done z => liftComp (finish z) (unifSpec + Issuance.Send F R₁ R₂ L)
  | _, .toss p k => liftComp p (unifSpec + Issuance.Send F R₁ R₂ L) >>= fun x => client (k x)
  | _, .issue m k => (liftM (((unifSpec + Issuance.Send F R₁ R₂ L)).query (.inr m)) : OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) (Option (R₁ × R₂))) >>= fun r => client (k r)
  | _, .enroll _ m _ yes no => liftComp (grant m) (unifSpec + Issuance.Send F R₁ R₂ L) >>= fun b =>
      if b then client yes else client no
  | _, .show _ m _ q k => liftComp (mock m q) (unifSpec + Issuance.Send F R₁ R₂ L) >>= fun y => client (k y)
  | _, .reveal _ m _ z k => (liftM (((unifSpec + Issuance.Send F R₁ R₂ L)).query (.inr m)) : OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) (Option (R₁ × R₂))) >>= fun r =>
      match r with
      | none => liftComp (finish z) (unifSpec + Issuance.Send F R₁ R₂ L)
      | some x => client (k x)

theorem calls {a : Fin n → Option (Fin L → F)} (p : Tree n (Fin L → F) (R₁ × R₂) Q Y A a)
    (s c : ℕ) (h : budget p s c) :
    IsQueryBoundP (client grant mock finish p) (fun u => u.isRight = true) (s+c) := by
  induction p generalizing s c with
  | done z => rw [client]; exact (Pair.coin_free _).mono (Nat.zero_le _)
  | toss _ _ ih | «show» _ _ _ _ _ ih =>
    rw [client]
    refine (isQueryBoundP_bind (n := 0) (m := s+c) (Pair.coin_free _) ?_).mono (Nat.zero_add _).le
    rw [budget] at h
    exact fun x _ => ih x _ _ (h x)
  | issue _ _ ih =>
    rw [client,isQueryBoundP_query_bind_iff]
    rw [budget] at h
    exact ⟨Or.inr (by omega),fun r => (ih r _ _ (h.2 r)).mono (by split <;> omega)⟩
  | enroll _ _ _ _ _ ih jh =>
    rw [client]
    rw [budget] at h
    refine (isQueryBoundP_bind (n := 0) (m := s+c) (Pair.coin_free _) ?_).mono (Nat.zero_add _).le
    intro b _
    cases b
    · exact jh _ _ h.2
    · exact ih _ _ h.1
  | reveal _ _ _ _ _ ih =>
    rw [client,isQueryBoundP_query_bind_iff]
    rw [budget] at h
    refine ⟨Or.inr (by omega),?_⟩
    rintro (_|r)
    · exact (Pair.coin_free _).mono (Nat.zero_le _)
    · exact (ih r _ _ (h.2 r)).mono (by split <;> omega)

end Socket.Credential.MultiUser.Tree
