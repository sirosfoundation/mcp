-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixRow

/-! Only the point and the raw vector are sent to the keyed signer. The local holder scalar stays out of the oracle specification. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


open MultiUser.Tree
variable {L n : ℕ} {Raw Q Y A B : Type}
    (grant : Item L Raw → ProbComp Bool) (mock : Item L Raw → Q → ProbComp Y)
    (finish : A → ProbComp B)
noncomputable def client : {a : Fin n → Option (Item L Raw)} →
    MultiUser.Tree n (Item L Raw) Signature Q Y A a → OracleComp (SignerSpec L Raw) B
  | _, .done z => liftComp (finish z) (SignerSpec L Raw)
  | _, .toss p k => liftComp p (SignerSpec L Raw) >>= fun x => client (k x)
  | _, .issue m k => (liftM (((SignerSpec L Raw)).query (.inr m.2)) : OracleComp (SignerSpec L Raw) (Option Signature)) >>= fun r => client (k r)
  | _, .enroll _ m _ yes no => liftComp (grant m) (SignerSpec L Raw) >>= fun b =>
      if b then client yes else client no
  | _, .show _ m _ q k => liftComp (mock m q) (SignerSpec L Raw) >>= fun y => client (k y)
  | _, .reveal _ m _ z k => (liftM (((SignerSpec L Raw)).query (.inr m.2)) : OracleComp (SignerSpec L Raw) (Option Signature)) >>= fun r =>
      match r with
      | none => liftComp (finish z) (SignerSpec L Raw)
      | some x => client (k x)

theorem calls {a : Fin n → Option (Item L Raw)} (p : MultiUser.Tree n (Item L Raw) Signature Q Y A a)
    (s c : ℕ) (h : budget p s c) :
    IsQueryBoundP (client grant mock finish p) (fun u => u.isRight = true) (s+c) := by
  induction p generalizing s c with
  | done z => rw [client]; exact (Honest.Online.private_coins _).mono (Nat.zero_le _)
  | toss _ _ ih | «show» _ _ _ _ _ ih =>
    rw [client]
    refine (isQueryBoundP_bind (n := 0) (m := s+c) (Honest.Online.private_coins _) ?_).mono (Nat.zero_add _).le
    rw [MultiUser.Tree.budget] at h
    exact fun x _ => ih x _ _ (h x)
  | issue _ _ ih =>
    rw [client,isQueryBoundP_query_bind_iff]
    rw [MultiUser.Tree.budget] at h
    exact ⟨Or.inr (by omega),fun r => (ih r _ _ (h.2 r)).mono (by split <;> omega)⟩
  | enroll _ _ _ _ _ ih jh =>
    rw [client]
    rw [MultiUser.Tree.budget] at h
    refine (isQueryBoundP_bind (n := 0) (m := s+c) (Honest.Online.private_coins _) ?_).mono (Nat.zero_add _).le
    intro b _
    cases b
    · exact jh _ _ h.2
    · exact ih _ _ h.1
  | reveal _ _ _ _ _ ih =>
    rw [client,isQueryBoundP_query_bind_iff]
    rw [MultiUser.Tree.budget] at h
    refine ⟨Or.inr (by omega),?_⟩
    rintro (_|r)
    · exact (Honest.Online.private_coins _).mono (Nat.zero_le _)
    · exact (ih r _ _ (h.2 r)).mono (by split <;> omega)

end DeviceBinding.SharpVec.WithPm.Mixed
