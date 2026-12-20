-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.Signature
import VCVio.OracleComp.Constructions.SampleableType

/-! # Randomized ECDSA signing and replay-log freshness

The signer uses a fresh uniform usable nonce on each query, including repeated messages.
This models randomized ECDSA with rejection sampling. RFC6979 deterministic signing is
outside this experiment. Each successful query contributes one entry to the log.

The device verification key is Q. The presented point K must equal the exact verification
point reconstructed from the signature. Freshness compares signatures modulo reflection
of the s scalar, which also reflects the verification point.
-/


namespace DeviceBinding
namespace Signing

open OracleComp OracleSpec

/-- The arithmetic of ECDSA uses the group-order scalar field. -/
abbrev Signature (F : Type) := F × F

variable {F P Msg : Type} [Field F] [AddCommGroup P] [Module F P]

/-- Reflection of the s scalar is the only equivalence suppressed in the freshness test. -/
def UpToSign (a b : Signature F) : Prop :=
  a.1 = b.1 ∧ (a.2 = b.2 ∨ a.2 = -b.2)

/-- The finite point reconstructed by ECDSA verification. -/
def verificationPoint (G Q : P) (h : F) (signature : Signature F) : P :=
  (h / signature.2) • G + (signature.1 / signature.2) • Q

/-- The ECDSA signature determined by a fixed signing nonce. -/
def signatureFromNonce (xModOrder : P → F) (G : P) (d h nonce : F) : Signature F :=
  let r := xModOrder (nonce • G)
  (r, (h + r * d) / nonce)

/-- The honest signer discards nonce choices that fail the ECDSA validity checks. -/
def NonceUsable (xModOrder : P → F) (G : P) (d h nonce : F) : Prop :=
  nonce ≠ 0 ∧ nonce • G ≠ 0 ∧ (signatureFromNonce xModOrder G d h nonce).1 ≠ 0 ∧
    (signatureFromNonce xModOrder G d h nonce).2 ≠ 0

section Finite

variable [Fintype F]

open Classical in
/-- Uniform rejection sampling is uniform over this set when it is nonempty. -/
noncomputable def usableNonces (xModOrder : P → F) (G : P) (d h : F) : Finset F :=
  Finset.univ.filter (NonceUsable xModOrder G d h)

open Classical in
/-- The signer returns a signature from a fresh uniform usable nonce. It refuses if
the given parameter and digest combination has no usable nonce. -/
noncomputable def randomizedSign (xModOrder : P → F) (G : P) (d h : F) :
    ProbComp (Option (Signature F)) :=
  if hasNonce : (usableNonces xModOrder G d h).Nonempty then
    let _ := SampleableType.finsetCoe _ hasNonce
    do
      let nonce ← $ᵗ ↥(usableNonces xModOrder G d h)
      pure (some (signatureFromNonce xModOrder G d h nonce.val))
  else pure none

end Finite

/-- An entry records the exact queried message and the returned signature. -/
abbrev Log (F Msg : Type) := List (Msg × Signature F)

/-- Freshness is indexed by the exact message and ignores only reflection in s. -/
def Fresh (log : Log F Msg) (message : Msg) (signature : Signature F) : Prop :=
  ¬ ∃ earlier ∈ log, earlier.1 = message ∧ UpToSign earlier.2 signature

/-- Strong signature forgery at the challenger's enrolled public key Q. -/
def StrongWin (xModOrder : P → F) (G Q : P) (hash : Msg → F) (log : Log F Msg)
    (message : Msg) (signature : Signature F) : Prop :=
  SignatureValid xModOrder G Q (hash message) signature.1 signature.2 ∧ Fresh log message signature

/-- The device presentation's candidate message, extracted signature and presented point K. -/
structure Claim (F P Msg : Type) where
  message : Msg
  signature : Signature F
  presentedK : P

/-- Authentication uses the exact point from signature recovery and scores strong freshness
at the enrolled key Q. -/
def ClaimWin (xModOrder : P → F) (G Q : P) (hash : Msg → F) (log : Log F Msg)
    (claim : Claim F P Msg) : Prop :=
  verificationPoint G Q (hash claim.message) claim.signature = claim.presentedK ∧
    StrongWin xModOrder G Q hash log claim.message claim.signature

/-- The oracle provides private coins and honest chosen-message signing. -/
abbrev SigningSpec (F Msg : Type) := unifSpec + (Msg →ₒ Option (Signature F))

variable [Fintype F]

/-- Every successful signing response appends one entry, irrespective of past messages. -/
noncomputable def signingImpl (xModOrder : P → F) (G : P) (hash : Msg → F) (d : F) :
    QueryImpl (SigningSpec F Msg) (StateT (Log F Msg) ProbComp) :=
  let signer : QueryImpl (Msg →ₒ Option (Signature F)) (StateT (Log F Msg) ProbComp) :=
    fun message st => do
      let reply ← randomizedSign xModOrder G d (hash message)
      let log := match reply with
        | none => st
        | some signature => st ++ [(message, signature)]
      pure (reply, log)
  fun query => match query with
    | .inl n => QueryImpl.ofLift unifSpec (StateT (Log F Msg) ProbComp) n
    | .inr message => signer message

/-- The original computation produces its candidate before any sibling replays.
The second computation performs the additional forwarded signing calls. -/
structure ReplayClient (F P Msg : Type) where
  State : Type
  original : P → OracleComp (SigningSpec F Msg) (Option (Claim F P Msg) × State)
  replays : P → State → OracleComp (SigningSpec F Msg) Unit

/-- The original log is a snapshot and survives after all forwarded replay calls. -/
structure LoggedOutcome (F P Msg : Type) where
  claim : Option (Claim F P Msg)
  originalLog : Log F Msg
  allLog : Log F Msg

/-- A fixed-key experiment with the same signer for the original execution and all replays. -/
noncomputable def loggedReplayRun (xModOrder : P → F) (G : P) (hash : Msg → F)
    (d : F) (client : ReplayClient F P Msg) : ProbComp (LoggedOutcome F P Msg) := do
  let Q := d • G
  let ((claim, privateState), originalLog) ←
    (simulateQ (signingImpl xModOrder G hash d) (client.original Q)).run []
  let (_, allLog) ← (simulateQ (signingImpl xModOrder G hash d) (client.replays Q privateState)).run
    originalLog
  pure ⟨claim, originalLog, allLog⟩

/-- A win scored against only the original execution's signing responses. -/
def OriginalWin (xModOrder : P → F) (G Q : P) (hash : Msg → F) (r : LoggedOutcome F P Msg) : Prop :=
  ∃ claim, r.claim = some claim ∧ ClaimWin xModOrder G Q hash r.originalLog claim

/-- A win scored against the signing responses of the original and every replay. -/
def AllReplayWin (xModOrder : P → F) (G Q : P) (hash : Msg → F) (r : LoggedOutcome F P Msg) : Prop :=
  ∃ claim, r.claim = some claim ∧ ClaimWin xModOrder G Q hash r.allLog claim

open Classical in
/-- Strong unforgeability up to the sign of s under the honest randomized signing oracle. -/
noncomputable def strongForgeExperiment (xModOrder : P → F) (G : P) (hash : Msg → F)
    (adv : P → OracleComp (SigningSpec F Msg) (Msg × Signature F)) : ProbComp Bool := do
  let _ : Nonempty {d : F // d ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  let _ := SampleableType.ofFintype {d : F // d ≠ 0}
  let d ← $ᵗ {d : F // d ≠ 0}
  let Q := d.val • G
  let ((message, signature), log) ← (simulateQ (signingImpl xModOrder G hash d.val) (adv Q)).run []
  pure (decide (StrongWin xModOrder G Q hash log message signature))

end Signing
end DeviceBinding
