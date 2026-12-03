-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplayExternal
import DeviceBinding.SharedShaTargetOracle

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

abbrev TargetPhysical := TargetPort + (ByteArray →ₒ Option (Signing.Signature P256Scalar))

private def targetPhysical {A : Type} (P : OracleComp TargetPort A) : OracleComp TargetPhysical A :=
  Signing.ReplayAuxiliary.embed P

/-- Route the actual public raw queries through the XMD target simulator.
The ECDSA operation remains a physical request on its original bytes. An
XMD failure ends this computation at its actual virtual table snapshot. -/
noncomputable def targetPhysicalClient {A : Type} (classify : B0Classifier) (P : OracleComp PublicPhysical A) :
    Cache → OracleComp TargetPhysical (Option A × Cache) :=
  OracleComp.recOn (motive := fun _ => Cache → OracleComp TargetPhysical (Option A × Cache)) P
    (fun a table => pure (some a, table)) fun t _ resume table => match t with
      | .inl (.inl n) => do
        let coin ← TargetPhysical.query (.inl (.inl n))
        resume coin table
      | .inl (.inr msg) => do
        let signature ← TargetPhysical.query (.inr msg)
        resume signature table
      | .inr key => do
        let (word, table) ← targetPhysical (targetClient classify (raw key) table)
        match word with
        | none => pure (none, table)
        | some digest => resume digest table

theorem targetPhysical_sign {A : Type} (classify : B0Classifier) (msg : ByteArray)
    (next : Option (Signing.Signature P256Scalar) → OracleComp PublicPhysical A) (table : Cache) :
    targetPhysicalClient classify ((PublicPhysical.query (.inl (.inr msg)) : OracleComp PublicPhysical _) >>= next) table =
      ((TargetPhysical.query (.inr msg) : OracleComp TargetPhysical _) >>= fun signature =>
        targetPhysicalClient classify (next signature) table) := rfl

theorem targetPhysical_sha {A : Type} (classify : B0Classifier) (key : ByteArray)
    (next : BindingDigest → OracleComp PublicPhysical A) (table : Cache) :
    targetPhysicalClient classify ((PublicPhysical.query (.inr key) : OracleComp PublicPhysical _) >>= next) table =
      (do
        let (word, table) ← targetPhysical (targetClient classify (raw key) table)
        match word with
        | none => pure (none, table)
        | some digest => targetPhysicalClient classify (next digest) table) := rfl

/-- The simulator-facing version of the public-key-only late adversary. Its
two outer interfaces supply XMD target words and chronological ECDSA replies. -/
noncomputable def externalTargetAdversary (shake : ByteArray → Prefix128) (client : ReplayClient)
    (fallback : ByteArray) (Q : P256Point) (table : Cache) :
    OracleComp TargetPhysical (Option (ByteArray × Signing.Signature P256Scalar) × Cache) :=
  targetPhysicalClient readAuthenticationB0 (externalLateAdversary shake client fallback Q) table

/-- Fix the external XMD target replies without resolving any ECDSA request. -/
def resolveTargets (targets : TargetKey → Word48) : QueryImpl TargetPhysical (OracleComp Physical)
  | .inl (.inl n) => Physical.query (.inl n)
  | .inl (.inr key) => pure (targets key)
  | .inr message => Physical.query (.inr message)

/-- A standard chosen-message adversary after fixing target XMD. Only the
private simulator coins and real signing oracle remain open. -/
noncomputable def fixedTargetSigningAdversary (targets : TargetKey → Word48) (shake : ByteArray → Prefix128)
    (client : ReplayClient) (fallback : ByteArray) (table : Cache) (Q : P256Point) :
    OracleComp Physical (ByteArray × Signing.Signature P256Scalar) :=
  (fun result => result.1.getD (fallback, (0, 0))) <$>
    simulateQ (resolveTargets targets) (externalTargetAdversary shake client fallback Q table)

end DeviceBinding.SharedShaReplay
