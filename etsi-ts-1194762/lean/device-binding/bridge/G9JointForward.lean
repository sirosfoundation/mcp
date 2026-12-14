-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9TableSetup

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

variable {limbs n L : ℕ} {State : Type}

abbrev ForwardPort (L : ℕ) := unifSpec + SignSpec BLSScalar BlsG1 L

variable (base : BbsEphRequest limbs n L) (bp2 : BlsG2)
    (key : Material base bp2) (pol : RegisteredIssuerPolicy L)

/-- Only admitted requests go to the external signing oracle. Each such
request is sent once, including any that the signer itself refuses. -/
def forwardMessage (M : Message L) : OracleComp (ForwardPort L) (Option Signature) :=
  if pol.admits M then (ForwardPort L).query (.inr (fun i => pol.encode (M i)))
  else pure none

/-- Raw queries of the caller use the public original table. Internal
signer queries are not available to the forwarding algorithm. -/
def forwardHandle (H : PublicSHA) :
    QueryImpl (Issuance L) (StateT (Issued L) (OracleComp (ForwardPort L))) :=
  fun t => match t with
    | .inl addr => fun log => pure (H addr,log)
    | .inr M => fun log => do
        let r ← forwardMessage pol M
        pure (r,remember M r log)

def forwardRun (H : PublicSHA) (P : OracleComp (Issuance L) State) (log : Issued L) :=
  (simulateQ (forwardHandle pol H) P).run log

def encodedLog (log : Issued L) : List (Fin L → BLSScalar) :=
  (log.map Prod.fst).map fun M i => pol.encode (M i)

section World

variable (H : PublicSHA) (signer : Signer L)
    (I : Issuer BLSScalar BlsG1 L) (k : I.K)
    (actual : ∀ xs, I.sign k xs = run (signer xs) H)
include actual

private theorem message_world (M : Message L) (log : Issued L) :
    let r := run (issueCall pol signer M) H
    (simulateQ (signImpl I k) (forwardMessage pol M)).run (encodedLog pol log) =
      pure (r,encodedLog pol (remember M r log)) := by
  by_cases ok : pol.admits M
  · simp only [forwardMessage,issueCall,ite_eq_left ok,simulateQ_spec_query,StateT.run,signImpl,actual]
    cases run (signer (fun i => pol.encode (M i))) H <;> rfl
  · simp only [forwardMessage,issueCall,ite_eq_right ok,simulateQ_pure]
    rfl

/-- Fixed-table phase one. The local state exposes the raw successful
records, including their signatures. The independent challenger state
contains exactly their encoded vectors, in order and with multiplicity. -/
theorem forward_world (P : OracleComp (Issuance L) State) (log : Issued L) :
    let r := run (issueRun pol signer P log) H
    (simulateQ (signImpl I k) (forwardRun pol H P log)).run (encodedLog pol log) =
      pure (r,encodedLog pol r.2) := by
  induction P using OracleComp.inductionOn generalizing log with
  | pure v =>
    simp [forwardRun,issueRun,run]
    exact ⟨rfl,rfl⟩
  | query_bind q f ih =>
    cases q with
    | inl a =>
      rw [issueRun_read]
      have step : (forwardHandle pol H (.inl a)).run log =
          (pure (H a,log) : OracleComp (ForwardPort L) _) := rfl
      simp only [forwardRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, step, pure_bind]
      exact ih (H a) log
    | inr M =>
      rw [issueRun_reply]
      have step : (forwardHandle pol H (.inr M)).run log =
          (forwardMessage pol M >>= fun r => pure (r,remember M r log)) := rfl
      simp only [forwardRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, step, bind_assoc,
        pure_bind, message_world pol H signer I k actual M log]
      exact ih _ _

end World

theorem forward_budget (H : PublicSHA) (P : OracleComp (Issuance L) State) (log : Issued L)
    (s : ℕ) (bound : IsQueryBoundP P (fun t => t.isRight = true) s) :
    IsQueryBoundP (forwardRun pol H P log) (fun _ => True) s := by
  induction P using OracleComp.inductionOn generalizing log s with
  | pure v => simp [forwardRun]
  | query_bind q f ih =>
    rw [isQueryBoundP_query_bind_iff] at bound
    simp only [forwardRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases q with
    | inl a =>
      have step : (forwardHandle pol H (.inl a)).run log =
          (pure (H a,log) : OracleComp (ForwardPort L) _) := rfl
      simp at bound
      rw [step,pure_bind]
      exact ih (H a) log _ (bound _)
    | inr M =>
      have step : (forwardHandle pol H (.inr M)).run log =
          (forwardMessage pol M >>= fun r => pure (r,remember M r log)) := rfl
      simp at bound
      rw [step,bind_assoc]
      simp only [pure_bind]
      have one : IsQueryBoundP (forwardMessage pol M) (fun _ => True) 1 := by
        unfold forwardMessage
        split
        · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
        · exact isQueryBoundP_pure _ _ _
      exact (isQueryBoundP_bind (m := s-1) one fun r _ =>
        ih r _ _ (bound.2 r)).mono (by omega)

variable (sign : Signing L) (pre : Before L State)
    (template : AnnexPresentationRequest) (cred : AnnexCredentialRequest)
local notation "Text" => bytes (configuredDomainPayload base)

/-- The public forwarder needs no issuer scalar and does not compute a
signature. It supplies the same schema and domain to the caller. -/
def forwardSetup (H : PublicSHA) : OracleComp (ForwardPort L) (Record L State) := do
  let name := H (registeredSchemaAddress base.scope.issuerSchema)
  let d := bbsScalarView (toFieldWord (fixedExpand H Text issuerDomainTag))
  let r ← forwardRun pol H (pre name d) []
  pure ⟨name,d,r.1,r.2⟩

theorem forwardSetup_budget (H : PublicSHA) (s : ℕ)
    (issues : ∀ a d, IsQueryBoundP (pre a d) (fun t => t.isRight = true) s) :
    IsQueryBoundP (forwardSetup base pol pre H) (fun _ => True) s := by
  unfold forwardSetup
  rw [bind_pure_comp,isQueryBoundP_map_iff]
  exact forward_budget pol H _ [] s (issues _ _)

/-- The actual installed issuer, at a fixed original public SHA. Only
the oracle has access to the key and the signing implementation. -/
theorem forwardSetup_world (H : PublicSHA) :
    let x := run (setup base bp2 key pol sign pre) H
    let I := ((atSetup base template cred x).issuerSetup bp2).issuerModel
      (pure ()) (fun _ => installed base bp2 key template cred x)
      (fun _ xs => run (sign key.scalar x.domain xs) H)
    (simulateQ (signImpl I ()) (forwardSetup base pol pre H)).run [] =
      pure (x,(x.signed.map Prod.fst).map fun M i => pol.encode (M i)) := by
  intro x I
  let name := H (registeredSchemaAddress base.scope.issuerSchema)
  let d := bbsScalarView (toFieldWord (fixedExpand H Text issuerDomainTag))
  have dom : x.domain = d := congrArg Record.domain (setup_exact base bp2 key pol sign pre H)
  have actual (xs : Fin L → BLSScalar) : I.sign () xs = run (sign key.scalar d xs) H := by
    rw [← dom]
    rfl
  have law := forward_world pol H (sign key.scalar d) I () actual (pre name d) []
  change (simulateQ (signImpl I ()) (forwardRun pol H (pre name d) [])).run [] = _ at law
  simp only [forwardSetup, simulateQ_bind, StateT.run_bind, simulateQ_pure]
  rw [law,pure_bind]
  unfold x
  rw [setup_exact]
  rfl

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
