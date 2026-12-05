-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplay
import DeviceBinding.ReplayAuxiliarySchedule

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

abbrev Addressed := Signing.Table.ReplySpec P256Scalar ByteArray
abbrev ReplayMemo := Signing.SigningTapeMemo P256Scalar ByteArray

/-- Forward a logical signing request at its ordinal and retain its reply in the pass log. -/
def addressPhysical : QueryImpl Physical
    (StateT (Signing.PassLog P256Scalar ByteArray) (OracleComp Addressed))
  | .inl n => StateT.lift (Addressed.query (.inl n))
  | .inr msg => fun log => (fun reply => (reply, Signing.advanceLog log msg reply)) <$>
      (Addressed.query (.inr (log.1, msg)) : OracleComp Addressed _)

/-- Freeze the prover's private coins across callbacks, and reuse a prior
signing reply at the same ordinal and original message. Public SHA and SHAKE
calls continue to the physical oracle, including calls during verification. -/
def tapePass {Out : Type} (P : OracleComp Client Out) (memo : ReplayMemo) :
    OracleComp Client ((Out × SigningLog) × ReplayMemo) :=
  Signing.ReplayAuxiliary.forwardTapePass
    ((fun (z : Out × Signing.PassLog P256Scalar ByteArray) => (z.1, z.2.2)) <$>
      (simulateQ (Signing.ReplayAuxiliary.relay addressPhysical) P).run (0, [])) memo

theorem addressPhysical_signStep (t : Physical.Domain) (st : Signing.PassLog P256Scalar ByteArray) :
    IsQueryBoundP ((addressPhysical t).run st) (fun u => u.isRight = true)
      (if t.isRight = true then 1 else 0) := by
  cases t with
  | inl n =>
    change IsQueryBoundP ((StateT.lift (Addressed.query (.inl n)) :
      StateT (Signing.PassLog P256Scalar ByteArray) (OracleComp Addressed) _).run st) _ 0
    rw [StateT.run_lift, ← Nat.zero_add 0]
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp))
      (fun _ _ => isQueryBoundP_pure _ _ _)
  | inr msg =>
    change IsQueryBoundP (_ <$> (Addressed.query (.inr (st.1, msg)) : OracleComp Addressed _)) _ 1
    rw [isQueryBoundP_map_iff]
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

/-- Resetting the cursors for a replay and caching signing replies spends
at most the source program's signing budget. -/
theorem tapePass_signBudget {Out : Type} (P : OracleComp Client Out) (memo : ReplayMemo) (s : Nat)
    (bound : IsQueryBoundP P (fun t => Signing.ReplayAuxiliary.baseCost Sum.isRight t = true) s) :
    IsQueryBoundP (tapePass P memo) (fun t => Signing.ReplayAuxiliary.baseCost Sum.isRight t = true) s := by
  unfold tapePass
  apply Signing.ReplayAuxiliary.forwardTapePass_baseBudget
  rw [isQueryBoundP_map_iff]
  apply Signing.ReplayAuxiliary.relay_baseBudget _ Sum.isRight Sum.isRight addressPhysical_signStep _ _ s bound

theorem addressed_public (query : ReplayAux.Domain) (log : Signing.PassLog P256Scalar ByteArray) :
    ((Signing.ReplayAuxiliary.relay addressPhysical) (.inr query)).run log =
      (fun a => (a, log)) <$> ((Addressed + ReplayAux).query (.inr query) :
        OracleComp (Addressed + ReplayAux) (ReplayAux.Range query)) := rfl

/-- A replay observer is itself a physical client. It may inspect the original
output and the selected replay responses through public oracle calls. -/
structure ReplayClient where
  State : Type
  original : P256Point → OracleComp Client (Option (Signing.LateTarget P256Point ByteArray) × State)
  replays : P256Point → State → OracleComp Client (Option (Signing.Signature P256Scalar))

/-- The existing bounded scheduler performs the original callback and each
chosen replay. Its public operations remain available in the scheduler's
original and replay decisions as well as inside the passes. -/
def cappedClient {Key Answer Retained : Type}
    (centre : OracleComp Client Key)
    (pass : P256Point → Key → OracleComp Client Answer)
    (target : Key → Answer × SigningLog → Option (Signing.LateTarget P256Point ByteArray))
    (rest : Key → Answer × SigningLog →
      OracleComp (Signing.ReplayAuxiliary.OpenSchedule Key (Answer × SigningLog) ReplayAux) Retained)
    (recover : Retained → OracleComp Client (Option (Signing.Signature P256Scalar)))
    (fuel : Nat) : ReplayClient where
  State := Signing.ReplayAuxiliary.OpenState ReplayMemo Key (Answer × SigningLog) Retained ReplayAux
  original Q := Signing.ReplayAuxiliary.openOriginal
    (fun Q => Signing.ReplayAuxiliary.embed (Signing.initSigningTape Q)) centre
    (fun Q key => tapePass (pass Q key)) target rest Q
  replays Q := Signing.ReplayAuxiliary.openCapped (fun key => tapePass (pass Q key)) recover fuel

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

/-- Lower one complete late experiment. Its physical signer survives across
original and replay calls. The actual final candidate's digest is a public
lookup made after replay, including when recovery supplies a fallback. -/
noncomputable def lateProgram (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) :
    OracleComp Raw (Signing.LateOutcome P256Scalar P256Point ByteArray × BindingDigest) := do
  let Q := secret • p256Generator
  let ((target, state), originalLog) ← lowerRaw (compileMarked secret shake (client.original Q) [])
  let (signature, allLog) ← lowerRaw (compileMarked secret shake (client.replays Q state) originalLog)
  let candidate := Signing.lateSignatureOutput fallback target signature
  let digest ← raw candidate.1
  pure (⟨target, signature, originalLog, allLog⟩, digest)

theorem lateProgram_run (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) :
    runPublic (lateProgram secret shake client fallback) table = (do
      let Q := secret • p256Generator
      let (((target, state), originalLog), table) ← runClient secret shake (client.original Q) [] table
      let ((signature, allLog), table) ← runClient secret shake (client.replays Q state) originalLog table
      let (digest, table) ← runPublic (raw (Signing.lateSignatureOutput fallback target signature).1) table
      pure ((⟨target, signature, originalLog, allLog⟩, digest), table)) := by
  simp only [lateProgram, runPublic, simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, runClient]

open Classical in
/-- Read the late-forgery outcome from the same raw execution, preserving the
original and physical replay logs in the actual event. -/
noncomputable def strongProgram (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) : OracleComp Raw Bool := do
  let (outcome, digest) ← lateProgram secret shake client fallback
  let candidate := Signing.lateSignatureOutput fallback outcome.target outcome.signature
  pure (decide (Signing.StrongWin p256XModOrder p256Generator (secret • p256Generator)
    (fun _ => InnerDigestSigning.p256Representative digest) outcome.allLog candidate.1 candidate.2))

end DeviceBinding.SharedShaReplay
