-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchParsedPartners

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryTransfer (RawSHA)
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {A : Type} {L limbs coreCount honest : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128)

private def verifierSHA (shake : ByteArray → Prefix128) : QueryImpl VerifierReads (OracleComp RawSHA)
  | .inl msg => RawSHA.query msg
  | .inr msg => pure (shake msg)

private theorem readerCost (shake : ByteArray → Prefix128) (R : OracleComp VerifierReads A) (q : Nat)
    (budget : IsQueryBoundP R (fun t => Sum.isLeft t = true) q) :
    IsQueryBoundP (simulateQ (verifierSHA shake) R) (fun _ => True) q := by
  apply budget.simulateQ_of_step
  · intro t h
    cases t with
    | inl k => exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    | inr k => simp at h
  · intro t h
    cases t with
    | inl k => simp at h
    | inr k => exact isQueryBoundP_pure _ _ _

variable (wallet : OracleComp (MultiUser.Ports honest) ByteArray) (tape : TapeState) (reply : DigestReplies honest)
variable (reads : List PrefixHashRead)

/-- Earlier raw SHA replies have priority across the entire signed wallet,
selected byte parser and all native-verifier reads, including the first
public hash read made on a newly signed byte string. -/
noncomputable def registeredWithHistory : OracleComp RawSHA (Option Obs) :=
  withPrefix (fun msg => PrefixHashRead.shaAt msg reads)
    (registeredRaw base I v parsed req source p pk nonce shake (signedRaw reply wallet tape 0))

theorem registeredWithHistory_budget (qWallet qRead : Nat)
    (hw : IsQueryBoundP wallet (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead) :
    IsQueryBoundP (registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads)
      (fun _ => True) (qWallet+qRead) := by
  apply withPrefix_budget
  apply isQueryBoundP_bind (signedRaw_budget reply wallet tape 0 qWallet hw)
  intro wire _
  exact readerCost _ _ qRead (hr wire)

/-- A returned observation uses the recorded SHA value on every prior hit
and the actual virtual response on every miss, throughout its registered
scalar, binding digest, and device challenge derivations. -/
theorem registeredWithHistory_exact (table : ByteArray → BindingDigest) (o : Obs)
    (found : runAt (registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads) table = some o) :
    let effective := fun msg => (PrefixHashRead.shaAt msg reads).getD (table msg)
    o = fixedObservation (profile := p) base.pedersen v effective shake parsed o.output := by
  rw [registeredWithHistory, withPrefix_run] at found
  exact registeredRaw_exact base I v parsed req source p pk nonce _ shake _ o found

/-- Finite first-passing search for the actual per-wire registered reader
running on one digest-sensitive indexed wallet response family. Failed
parses cannot score; the supplied predicate inspects the typed observation. -/
theorem registeredWithHistory_miss (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
    (outside : ByteArray → BindingDigest) (check : Obs → Bool) (qWallet qRead ht hx hb T U V : Nat)
    (hw : IsQueryBoundP wallet (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead) :
    let raw := registeredWithHistory base I v parsed req source p pk nonce shake wallet tape reply reads
    let score := fun z : Option Obs => z.any check
    let payload := fun z : Option Obs => (z.map fun o => bbsPayload base.pedersen v o.output).getD ByteArray.empty
    Pr{let z ← commonPartners (limbs := limbs) (reps := base.transfer.reps) (scheduledRound p) fits outside raw score parsedRoot payload T U V}[score z.center = true ∧ z.miss] ≤
      deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V := by
  intro raw score payload
  exact commonPartners_miss _ _ indexFits outside raw score parsedRoot payload _ _ _ _ _ _ _
    (registeredWithHistory_budget base I v parsed req source p pk nonce shake wallet tape reply reads _ _ hw hr)

end DeviceBinding.AnonymousEnrollment.Search
