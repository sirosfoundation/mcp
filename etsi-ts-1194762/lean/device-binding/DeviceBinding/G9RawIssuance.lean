-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PrefixReplay
import DeviceBinding.G9SchemaReadback

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200

/-! Raw SHA with a separate issuance interface. Wallet and issuer reads go to
the same table, including reads before a refusal. Successful records are in
the order used by Socket.phase1Impl (newest first). Private coins are fixed.
The signing algorithm can make raw calls. The pure specialization is gameIssue. -/

variable {L : Nat} {State : Type}

abbrev Message (L : Nat) := Fin L → RawIssuerMessage
abbrev Signature := BlsG1 × BLSScalar
abbrev Issuance (L : Nat) := RawSHA + IssSpec BLSScalar BlsG1 RawIssuerMessage L
abbrev Issued (L : Nat) := List (Message L × Signature)
abbrev Signer (L : Nat) := (Fin L → BLSScalar) → OracleComp RawSHA (Option Signature)

variable (pol : RegisteredIssuerPolicy L) (signer : Signer L)

def issueCall (M : Message L) : OracleComp RawSHA (Option Signature) :=
  if pol.admits M then signer (fun i => pol.encode (M i)) else pure none

theorem pure_issuer (I : Issuer BLSScalar BlsG1 L) (k : I.K) (M : Message L) :
    issueCall pol (fun xs => pure (I.sign k xs)) M =
      pure (gameIssue (I := I) pol.encode pol.admits k M) := by
  simp only [issueCall,gameIssue]
  split <;> rfl

def remember (M : Message L) (r : Option Signature) (log : Issued L) : Issued L :=
  match r with
  | none => log
  | some sig => (M,sig) :: log

def handle : QueryImpl (Issuance L) (StateT (Issued L) (OracleComp RawSHA)) :=
  fun t => match t with
    | .inl addr => fun log => do
        let v ← RawSHA.query addr
        pure (v,log)
    | .inr M => fun log => do
        let reply ← issueCall pol signer M
        pure (reply, remember M reply log)

def issueRun (P : OracleComp (Issuance L) State) (log : Issued L) :=
  (simulateQ (handle pol signer) P).run log

def AllSigned (H : PublicSHA) (log : Issued L) : Prop :=
  ∀ r ∈ log, pol.admits r.1 ∧ run (signer fun i => pol.encode (r.1 i)) H = some r.2

private theorem next_signed (H : PublicSHA) (M : Message L) (log : Issued L)
    (ok : AllSigned pol signer H log) :
    AllSigned pol signer H (remember M (run (issueCall pol signer M) H) log) := by
  unfold issueCall
  split
  next admissible =>
    cases answer : run (signer fun i => pol.encode (M i)) H with
    | none => exact ok
    | some sig =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | old
      · exact ⟨admissible,answer⟩
      · exact ok _ old
  next => exact ok

theorem issueRun_read (addr : ByteArray)
    (k : BindingDigest → OracleComp (Issuance L) State) (log : Issued L) (H : PublicSHA) :
    run (issueRun pol signer ((Issuance L).query (.inl addr) >>= k) log) H =
      run (issueRun pol signer (k (H addr)) log) H := by
  simp only [issueRun, simulateQ_bind,simulateQ_spec_query,StateT.run_bind,execute_bind]
  rfl

theorem issueRun_reply (M : Message L)
    (k : Option Signature → OracleComp (Issuance L) State) (log : Issued L) (H : PublicSHA) :
    run (issueRun pol signer ((Issuance L).query (.inr M) >>= k) log) H =
      let r := run (issueCall pol signer M) H
      run (issueRun pol signer (k r) (remember M r log)) H := by
  simp only [issueRun, simulateQ_bind,simulateQ_spec_query,StateT.run_bind,execute_bind]
  have step : (handle pol signer (.inr M)).run log =
      (issueCall pol signer M >>= fun r => pure (r,remember M r log)) := rfl
  rw [step,execute_bind]
  rfl

theorem issueRun_signed (P : OracleComp (Issuance L) State) (H : PublicSHA)
    (log : Issued L) (ok : AllSigned pol signer H log) :
    AllSigned pol signer H (run (issueRun pol signer P log) H).2 := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure x => exact ok
  | query_bind q k ih =>
    cases q with
    | inl addr =>
      rw [issueRun_read]
      exact ih _ _ ok
    | inr M =>
      rw [issueRun_reply]
      exact ih _ _ (next_signed pol signer H M log ok)

theorem issued_log (P : OracleComp (Issuance L) State) (H : PublicSHA) :
    let log := (run (issueRun pol signer P []) H).2
    ∀ M ∈ log.map Prod.fst, pol.admits M ∧ (run (issueCall pol signer M) H).isSome := by
  intro log M hM
  obtain ⟨⟨N,sig⟩,hm,rfl⟩ := List.mem_map.mp hM
  obtain ⟨ok,e⟩ := issueRun_signed pol signer P H [] (by simp [AllSigned]) _ hm
  refine ⟨ok,?_⟩
  simp only [issueCall,ite_eq_left ok,e,Option.isSome_some]

/-- Only issuer calls can spend the signing allowance. All public reads made
inside the issuer count even when the answer is a refusal. -/
theorem issueRun_budget (P : OracleComp (Issuance L) State) (log : Issued L)
    (h s b : ℕ) (reads : IsQueryBoundP P (fun t => t.isLeft = true) h)
    (issues : IsQueryBoundP P (fun t => t.isRight = true) s)
    (per : ∀ xs, IsQueryBoundP (signer xs) (fun _ => True) b) :
    IsQueryBoundP (issueRun pol signer P log) (fun _ => True) (h+s*b) := by
  induction P using OracleComp.inductionOn generalizing log h s with
  | pure _ => exact isQueryBoundP_pure _ _ _
  | query_bind q k ih =>
    rw [isQueryBoundP_query_bind_iff] at reads issues
    simp only [issueRun, simulateQ_bind,simulateQ_spec_query,StateT.run_bind]
    cases q with
    | inl addr =>
      have step : (handle pol signer (.inl addr)).run log =
          ((RawSHA.query addr : OracleComp RawSHA BindingDigest) >>= fun x => pure (x,log)) := rfl
      rw [step,bind_assoc]
      simp only [pure_bind]
      rw [isQueryBoundP_query_bind_iff]
      simp at reads issues
      refine ⟨.inr (by omega),fun x => ?_⟩
      exact (ih x log _ _ (reads.2 x) (issues x)).mono (by simp; omega)
    | inr M =>
      have step : (handle pol signer (.inr M)).run log =
          (issueCall pol signer M >>= fun x => pure (x,remember M x log)) := rfl
      rw [step,bind_assoc]
      simp only [pure_bind]
      have cost : IsQueryBoundP (issueCall pol signer M) (fun _ => True) b := by
        unfold issueCall
        split
        · exact per _
        · exact isQueryBoundP_pure _ _ _
      simp at reads issues
      have calcSize : h + s*b = b + (h + (s-1)*b) := by
        rw [Nat.sub_mul,Nat.one_mul]
        have := Nat.mul_le_mul_right b (show 1 ≤ s from issues.1)
        omega
      rw [calcSize]
      exact isQueryBoundP_bind cost fun x _ => ih x _ _ _ (reads x) (issues.2 x)

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
