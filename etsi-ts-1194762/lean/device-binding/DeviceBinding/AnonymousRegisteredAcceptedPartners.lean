-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSearchRowsLaw

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript ENNReal
open MultiUser MultiUser.DigestSigning Signing.ReplayAuxiliary
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryTrials SharedShaReplay.AuxiliaryXmd
open SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting
open scoped Classical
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


/-- The selected original passes the full verifier, but the client fails
to return one selection containing both a SHAKE sibling and every required
auxiliary sibling (including the BBS proof). -/
def acceptedMissingPartners (p : Profile) (fit : base.transfer.bc ≤ 256) (check : Obs → Bool)
    (S T U V : Nat) (rows : List Row) : Prop :=
  (∃ o : Row, rows.getLast? = some o ∧ o.1.original.accepted.isSome) ∧
  ¬ ∃ z, pickRegistered base p fit check S T U V rows = some z ∧ z.shake ≠ none ∧ ¬ z.auxMiss

omit [SampleableType Nonce] in
theorem acceptedMissingPartners_iff (p : Profile) (fit : base.transfer.bc ≤ 256) (check : Obs → Bool)
    (S T U V : Nat) (rows : List Row)
    (admission : ∀ o : Row, rows.getLast? = some o → o.1.original.accepted.isSome →
      ∃ c a, rowCenter base o = some c ∧ o.1.parsed = some a ∧ check a = true) :
    acceptedMissingPartners base p fit check S T U V rows ↔ rowsSearchMiss base p fit check rows S T U V := by
  constructor
  · rintro ⟨⟨o,old,accepted⟩,missing⟩
    obtain ⟨c,a,center,observed,passes⟩ := admission o old accepted
    refine ⟨o,c,a,old,center,observed,passes,?_⟩
    cases selected : pickRegistered base p fit check S T U V rows with
    | none => exact Or.inl (fun _ eq => (by cases eq))
    | some z =>
      by_cases fail : z.shake = none
      · exact Or.inl (fun w h => (Option.some.inj h) ▸ fail)
      · have aux : z.auxMiss := Classical.byContradiction (fun h => missing ⟨z,selected,fail,h⟩)
        exact Or.inr (fun w h => (Option.some.inj h) ▸ aux)
  · rintro ⟨o,c,a,old,center,_,_,missing⟩
    have accepted : o.1.original.accepted.isSome := by
      cases h : o.1.original.accepted with
      | none => simp [rowCenter,h] at center
      | some _ => rfl
    refine ⟨⟨o,old,accepted⟩,?_⟩
    rintro ⟨z,selected,shake,aux⟩
    exact missing.elim (fun h => shake (h z selected)) (fun h => aux (h z selected))

/-- The numerical search bound pays for every accepting original lacking
a full selected partner set, provided the actual retained full-verifier
row is admitted on the reached public tables. -/
theorem registeredAcceptedMissingPartners_le (logs : Logs honest)
    (p : Profile) (fits : base.transfer.bc ≤ 256) (fitI : limbs*base.transfer.reps ≤ 65536) (check : Obs → Bool)
    (S T U V : Nat) (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses base I v parsed req tail)
    (encodeInj : Function.Injective encode)
    (sameNonce : ∀ p pk n, (req p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (qKeys qIssue h s r ht hx hb hs : Nat)
    (keyBound : ∀ pub, IsQueryBoundP (choose pub) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r)
    (admit : ∀ rows ∈ support (registeredReplayRowsGame base I v parsed req source schema choose pre wallet encode logs p S T U V),
      ∀ o, rows.getLast? = some o → o.1.original.accepted.isSome →
      ∃ c a, rowCenter base o = some c ∧ o.1.parsed = some a ∧ check a = true)
    (ν : ENNReal) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qPre + registeredSearchRowsSHA base p S T U V h s r + registeredFieldB0Extra p U
    Pr{let rows ← registeredReplayRowsGame base I v parsed req source schema choose pre wallet encode logs p S T U V}[
      acceptedMissingPartners base p fits check S T U V rows] ≤
      registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro qPre qOriginal Q
  refine (prEvent_mono_of_support _ _ (fun rows => rowsSearchMiss base p fits check rows S T U V) ?_).trans ?_
  · intro rows reached
    exact (acceptedMissingPartners_iff base p fits check S T U V rows (admit rows reached)).mp
  · exact registeredReplayRowsGame_miss_le base I v parsed req source schema choose pre wallet encode logs p fits fitI check
      S T U V tail addresses encodeInj sameNonce pairing bp2 qKeys qIssue h s r ht hx hb hs keyBound issueBound
      walletBound signBound sourceBound ν point

end DeviceBinding.AnonymousEnrollment.Search
