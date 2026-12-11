-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSearchFinal
import DeviceBinding.AnonymousRegisteredRecoveryGame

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

omit [SampleableType Nonce] in
/-- Dropping the optional evidence wrapper gives the selected rows, including
the empty list when no oldest row exists. -/
theorem registeredEvidence_rows (p : Profile) (st : Ctx) (n : Nonce) (reads : List PrefixHashRead)
    (rows : List Row) : ((registeredEvidence base I schema p st n reads rows).map RegisteredEvidence.rows).getD [] = rows := by
  cases h : rows.getLast? with
  | none =>
    have he : rows = [] := List.getLast?_eq_none_iff.mp h
    subst rows
    rfl
  | some last => simp [registeredEvidence,h]

/-- At each key vector and initial signing history, the public wallet returns
the very rows measured by the search theorem. Both handle registration abort
with an empty list. -/
theorem registeredReplay_rows_raw (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) :
    (fun z => (z.1.map RegisteredEvidence.rows).getD []) <$>
      MultiUser.run keys (registeredReplayClient base I v parsed req source schema choose pre
        (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys)) logs =
    registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs >>=
      registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V := by
  unfold registeredReplayClient
  rw [← registeredPrefixPorts,registeredPrefixPorts_recorded_eq]
  simp only [bind_map_left,MultiUser.run_bind,map_bind,registeredSearchSetupRaw]
  apply bind_congr
  rintro ⟨⟨⟨prepared,reads⟩,sh⟩,past⟩
  cases prepared with
  | none => rfl
  | some item =>
    rcases item with ⟨ctx,n⟩
    simp only [recordedSetupContext,Option.map_some,registeredSearchAfter,registeredRawRows]
    rw [MultiUser.run_bind, MultiUser.nativeCoins]
    simp only [bind_map_left,map_bind]
    apply bind_congr
    intro words
    simp only [bind_pure_comp,MultiUser.run,simulateQ_map,StateT.run_map,Functor.map_map,
      registeredEvidence_rows]

/-- Project the actual native accountability client onto the returned search
rows without changing any preceding registration, signing or hash queries. -/
noncomputable def registeredReplayRowsGame (logs : Logs honest) (p : Profile) (S T U V : Nat) :
    ProbComp (List Row) := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    ((fun z => (z.1.map RegisteredEvidence.rows).getD []) <$>
      MultiUser.run keys (registeredReplayClient base I v parsed req source schema choose pre
        (fun n => (encode n).val) wallet p S T U V (honestPublicKey ∘ keys)) logs) (fun _ => none)

theorem registeredReplayRowsGame_law (logs : Logs honest) (p : Profile) (S T U V : Nat) :
    Prod.fst <$> registeredSearchRun base I v parsed req source schema choose pre wallet encode logs p S T U V =ᵈ
      registeredReplayRowsGame base I v parsed req source schema choose pre wallet encode logs p S T U V := by
  unfold registeredReplayRowsGame registeredSearchRun
  simp only [map_bind]
  apply _root_.EvalDistEq.bind_right
  intro keys
  rw [registeredReplay_rows_raw]
  exact registeredSearchExperiment_rows base I v parsed req source schema choose pre wallet encode keys logs p S T U V

/-- The probability of a miss for the accountability client's own selected
rows has the same search, prior-read and field-collision allowances. -/
theorem registeredReplayRowsGame_miss_le (logs : Logs honest)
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
    (ν : ENNReal) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qPre + registeredSearchRowsSHA base p S T U V h s r + registeredFieldB0Extra p U
    Pr{let rows ← registeredReplayRowsGame base I v parsed req source schema choose pre wallet encode logs p S T U V}[
      rowsSearchMiss base p fits check rows S T U V] ≤
      registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro qPre qOriginal Q
  rw [← (registeredReplayRowsGame_law base I v parsed req source schema choose pre wallet encode logs p S T U V).prEvent_eq,
    prEvent_map]
  exact registeredSearchRun_miss_le base I v parsed req source schema choose pre wallet encode logs p fits fitI check
    S T U V tail addresses encodeInj sameNonce pairing bp2 qKeys qIssue h s r ht hx hb hs keyBound issueBound
    walletBound signBound sourceBound ν point

end DeviceBinding.AnonymousEnrollment.Search
