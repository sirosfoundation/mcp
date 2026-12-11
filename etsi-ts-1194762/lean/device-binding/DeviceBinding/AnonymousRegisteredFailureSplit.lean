-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredEvidenceLaw

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

variable {L limbs N honest controlled : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L base.transfer.bx limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (encode : Nonce → AnnexVerifierNonce)

local notation "Ctx" => PublicPrefix schema I.PK BlsG1 State honest controlled
local notation "Captured" => Option (Ctx × Nonce) × List PrefixHashRead
local notation "Stage" => (Captured × LocalShakeCache) × Logs honest
local notation "Row" => LayoutRow base × WalletLog honest
local notation "Obs" => InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps
local notation "Report" => List Row × Bool × Bool

local notation "E" => RegisteredEvidence schema base I.PK Nonce honest controlled

local notation "pg" => base.pedersen
variable (p : Profile) (valid : base.transfer.Valid) (S T U V : Nat) (check : InnerDigestNative.Observation (SelectedOutput base) limbs base.transfer.reps → Bool)
local notation "client" => registeredEvidenceRun base I v parsed req source schema choose pre wallet encode p S T U V
local notation "output" => registeredAccountabilityOutput base I v schema (fun n => (encode n).val) p valid S T U V (fun _ _ => check)

/-- The single selected partner record has a physical SHAKE sibling and
all of the BBS/auxiliary siblings required by the registered extractor. -/
def completePartners (e : E) : Prop :=
  ∃ z, pickRegistered base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check S T U V e.rows = some z ∧ z.shake ≠ none ∧ ¬z.auxMiss

/-- Only after the partner search completed, the returned witness fails
to explain an accepted original through an original successful issuance. -/
def completedButUnexplained (z : Option E × Logs honest) : Prop :=
  ∃ e, z.1 = some e ∧ completePartners base I schema p valid S T U V check e ∧
    RecoveryMiss pg e.original ((output e).returned.map Prod.snd)

/-- A returned explanation names an honest enrollment whose exact message is
fresh in its original signing log. Histories added by replays are kept in z.2. -/
def completedHonestFresh (z : Option E × Logs honest) : Prop :=
  ∃ e w, z.1 = some e ∧ completePartners base I schema p valid S T U V check e ∧
    (output e).returned.map Prod.snd = some w ∧ RecoveredHonestFresh pg e.original w

/-- Charge frozen accountability failure in its own experiment. The two
residual terms still require the issuer/binding and honest-signature bounds. -/
theorem registeredFailure_le_search_and_residual
    (budget : ENNReal)
    (miss : Pr{let rows ← registeredReplayRowsGame base I v parsed req source schema choose pre wallet encode (fun _ => []) p S T U V}[
      acceptedMissingPartners base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check S T U V rows] ≤ budget) :
    Pr{let ret ← (registeredAccountabilityGame base I v parsed req source schema choose pre wallet (fun n => (encode n).val)
      p valid S T U V (fun _ _ => check))}[∃ r, ret = some r ∧ r.failure base I] ≤
      budget + Pr{let z ← client}[completedButUnexplained base I v schema encode p valid S T U V check z] +
        Pr{let z ← client}[completedHonestFresh base I v schema encode p valid S T U V check z] := by
  let m := fun z : Option E × Logs honest => acceptedMissingPartners base p (valid.challengeMax.trans (by decide : 128 ≤ 256)) check
    S T U V ((z.1.map RegisteredEvidence.rows).getD [])
  let u : Option E × Logs honest → Prop := completedButUnexplained base I v schema encode p valid S T U V check
  let f : Option E × Logs honest → Prop := completedHonestFresh base I v schema encode p valid S T U V check
  rw [← evidenceRun_accountability,prEvent_map]
  have mass : Pr{let z ← client}[m z] ≤ budget := by
    rw [← evidenceRun_rows,prEvent_map] at miss
    exact miss
  refine (prEvent_mono_of_support client _ (fun z => (m z ∨ u z) ∨ f z) ?_).trans ?_
  · rintro ⟨oe,hist⟩ reached ⟨r,h,failed⟩
    cases oe with
    | none => cases h
    | some e =>
      cases Option.some.inj h
      by_cases good : completePartners base I schema p valid S T U V check e
      · rcases failed with unissued | ⟨w,returned,fresh⟩
        · exact Or.inl (Or.inr ⟨e,rfl,good,unissued⟩)
        · exact Or.inr ⟨e,w,rfl,good,returned,fresh⟩
      · have accepts : e.original.Accepts := by
          rcases failed with unresolved | ⟨w,_,view,entry,i,expl,_,_⟩
          · exact unresolved.1
          · unfold Original.Accepts
            have retains : e.original.accepted = some view := expl.retained
            rw [retains]
            rfl
        obtain ⟨o,old,same⟩ := evidenceRun_oldestAccepted base I v parsed req source schema choose pre wallet encode p S T U V e hist reached
        have reads : o.1.original.accepted.isSome := same ▸ accepts
        exact Or.inl (Or.inl ⟨⟨o,old,reads⟩,good⟩)
  · exact (prEvent_or_le client (fun z => m z ∨ u z) f).trans <|
      add_le_add ((prEvent_or_le client m u).trans (add_le_add mass le_rfl)) le_rfl

end DeviceBinding.AnonymousEnrollment.Search
