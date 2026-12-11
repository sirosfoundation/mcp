-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredSearchFinalWallet
import DeviceBinding.AnonymousScheduleShakeCost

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

private noncomputable def registeredSearchSetupRaw (keys : Fin honest → EnrollmentSecret) (logs : Logs honest) :
    OracleComp Raw Stage :=
  MultiUser.run keys
    (registeredPrefixPortsRecorded I schema choose pre (Nonce := Nonce) (honestPublicKey ∘ keys)) logs

private noncomputable def registeredSearchAfter (keys : Fin honest → EnrollmentSecret) (p : Profile)
    (S T U V : Nat) (st : Stage) : OracleComp Raw (List Row) :=
  match st.1.1.1 with
  | none => pure []
  | some (ctx,n) =>
    registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
      (wallet ctx.walletState n) S T U V st.1.2 st.2

/-- Registration, the selected rows, and both observable probes run through
one ordinary lazy SHA table. Rejection returns an empty row list and clean flags. -/
noncomputable def registeredSearchExperiment (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) : OracleComp Raw Report :=
  registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs >>= fun st =>
    registeredSearchReport base (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st)
      p S T U V st.1.1.2

/-- The measured physical experiment uses the unprobed selected rows in
its output projection. Both flags can be erased without changing their law. -/
theorem registeredSearchExperiment_rows (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) :
    Prod.fst <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchExperiment base I v parsed req source schema choose pre wallet encode keys logs p S T U V)
        (fun _ => none) =ᵈ
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs >>=
          registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V) (fun _ => none) := by
  change Prod.fst <$> (Prod.fst <$> runPublic _ (fun _ => none)) =ᵈ Prod.fst <$> runPublic _ (fun _ => none)
  simp only [registeredSearchExperiment, rawRun_bind, map_bind, Functor.map_map]
  apply _root_.EvalDistEq.bind_right
  intro st
  simpa only [Signing.Table.run, runPublic, Functor.map_map] using
    registeredSearchReport_rows base
      (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1)
      p S T U V st.1.1.1.2 st.2

private theorem registeredSearchSetupRaw_budget (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (qKeys qIssue : Nat)
    (keyBound : IsQueryBoundP (choose (honestPublicKey ∘ keys)) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue) :
    IsQueryBoundP (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs)
      rawShaQuery (qKeys+qIssue) := by
  let pub := honestPublicKey ∘ keys
  let P := registeredPrefixPortsRecorded I schema choose pre (Nonce := Nonce) pub
  have law := registeredPrefixPorts_recorded_eq I schema choose pre (Nonce := Nonce) pub
  have sha : IsQueryBoundP P (fun t => t.isRight = true) (qKeys+qIssue) := by
    rw [← isQueryBoundP_map_iff (f := fun z => (recordedSetupContext I schema z.1,z.2)), ← law]
    exact registeredPrefixPorts_shaBudget I schema choose pre (Nonce := Nonce) pub qKeys qIssue keyBound issueBound
  have sign : IsQueryBoundP P (fun t => nativeSignCost t = true) 0 := by
    rw [← isQueryBoundP_map_iff (f := fun z => (recordedSetupContext I schema z.1,z.2)), ← law]
    exact registeredPrefixPorts_noSigning I schema choose pre (Nonce := Nonce) pub
  refine IsQueryBoundP.of_imp (fun q hq => ?_) (run_challengerShaBudget keys P logs (qKeys+qIssue) 0 sha sign)
  cases q <;> simp_all [rawShaQuery]

abbrev registeredSearchNativeReadCap (p : Profile) : Nat := limbs*base.transfer.reps+18+nativePaQueries p

def registeredSearchRowsSHA (p : Profile) (S T U V h s r : Nat) : Nat :=
  passCount p limbs S T U V * (3*(h+2*r+registeredSearchNativeReadCap base p+2)+s) + fieldRoleCount p*U +
    passCount p limbs S T U V * s

omit [SampleableType Nonce] in
private theorem registeredSearchAfter_budget (keys : Fin honest → EnrollmentSecret)
    (p : Profile) (S T U V h s r : Nat) (st : Stage)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    IsQueryBoundP (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st)
      rawShaQuery (registeredSearchRowsSHA base p S T U V h s r) := by
  unfold registeredSearchAfter
  rcases st.1.1.1 with _ | ⟨ctx,n⟩
  · exact isQueryBoundP_pure _ _ _
  · exact registeredRawRows_shaBudget base I v parsed req source keys p ctx.issuerKey (encode n).val (wallet ctx.walletState n)
      S T U V st.1.2 st.2 h s r (registeredSearchNativeReadCap base p) (walletBound _ _) (signBound _ _)
      (sourceBound _ _) (registeredVerifierReads_publicBudget base.pedersen v parsed)

private theorem walletShake_fromPublic (p : OracleComp (WalletClient honest) ByteArray) (q : Nat)
    (bound : IsQueryBoundP p (fun t => publicCost t = true) q) :
    IsQueryBoundP p asksShake q := by
  refine IsQueryBoundP.of_imp (fun u hit => ?_) bound
  rcases u with _ | (_ | _)
  · cases hit
  · cases hit
  · rfl

private theorem registeredSearchPinProjection (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) :
    (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs) (fun _ => none) >>= fun st =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1 >>=
          registeredPriorPinProbe base p st.1.1.1.2) st.2) =
      registeredNativePriorPinGame base I req source v parsed schema choose pre wallet encode keys logs p S T U V := by
  unfold registeredNativePriorPinGame registeredSearchSetupRaw
  apply bind_congr
  intro st
  unfold registeredSearchAfter
  rcases st.1.1.1.1 with _ | ⟨ctx,n⟩
  · rfl
  · rfl

/-- All-in physical search miss after actual registration. The wallet,
signer and source contracts are uniform over reachable wallet states,
nonces and verifier wires. Registration rejection has zero miss mass. -/
theorem registeredSearchExperiment_miss_le (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (fits : base.transfer.bc ≤ 256) (fitI : limbs*base.transfer.reps ≤ 65536) (check : Obs → Bool)
    (S T U V : Nat) (tail : ByteArray → Option DeviceBindingTailBytes)
    (addresses : NativeCenterAddresses base I v parsed req tail)
    (encodeInj : Function.Injective encode)
    (sameNonce : ∀ p pk n, (req p pk (encode n).val).nonce = (encode n).val)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
    (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
    (qKeys qIssue h s r ht hx hb hs : Nat)
    (keyBound : IsQueryBoundP (choose (honestPublicKey ∘ keys)) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r)
    (ν : ENNReal) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    let qPre := qKeys + qIssue
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    let Q := qPre + registeredSearchRowsSHA base p S T U V h s r + registeredFieldB0Extra p U
    Pr{let z ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (registeredSearchExperiment base I v parsed req source schema choose pre wallet encode keys logs p S T U V)
      (fun _ => none))}[rowsSearchMiss base p fits check z.1 S T U V] ≤
      registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro qPre qOriginal Q
  let qWallet := 3*h+s
  let start := registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs
  let finish : Stage → OracleComp Raw (List Row) := registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V
  let pins := fun st : Stage × Cache => Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (finish st.1 >>= registeredPriorPinProbe base p st.1.1.1.2) st.2
  let loss := registeredSearchSamplingLoss base p qWallet (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V
  have conditional (st : Stage × Cache) (seen : st ∈ support (runPublic start (fun _ => none))) :
      let draw := Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (finish st.1) id p S T U V) st.2
      Pr{let z ← draw}[rowsSearchMiss base p fits check z.1 S T U V] ≤
        loss + Pr{let pin ← pins st}[pin = true] + Pr{let z ← draw}[z.2 = true] := by
    have fieldLaw := registeredSearchReport_field base (finish st.1) p S T U V st.1.1.1.2 st.2
    have priorLaw := registeredSearchReport_prior base (finish st.1) p S T U V st.1.1.1.2 st.2
    intro draw
    rw [← fieldLaw.prEvent_eq (fun z => rowsSearchMiss base p fits check z.1 S T U V),prEvent_map,
      ← fieldLaw.prEvent_eq (fun z => z.2 = true),prEvent_map]
    change _ ≤ loss + Pr{let pin ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (finish st.1 >>= registeredPriorPinProbe base p st.1.1.1.2) st.2)}[pin = true] + _
    rw [← priorLaw.prEvent_eq (fun flag => flag = true),prEvent_map]
    have live := registeredPrefixPortsRecorded_live I schema choose pre (Nonce := Nonce)
      (honestPublicKey ∘ keys) keys logs seen
    rcases prep : st.1.1.1.1 with _ | ⟨ctx,n⟩
    · have stopped : finish st.1 = pure [] := by simp [finish, registeredSearchAfter, prep]
      rw [stopped]
      have miss : ¬ rowsSearchMiss base p fits check ([] : List Row) S T U V := by
        simp [rowsSearchMiss]
      simp [registeredSearchReport,registeredFieldB0Report,registeredPriorPinProbe,registeredFieldB0Pairs,
        readFieldB0Pairs,Signing.Table.run,StateT.run_pure,miss]
    · have next : finish st.1 =
          registeredRawRows base I v parsed req source keys p ctx.issuerKey (encode n).val
            (wallet ctx.walletState n) S T U V st.1.1.2 st.1.2 := by simp [finish, registeredSearchAfter, prep]
      rw [next]
      have readBound (wire : ByteArray) : IsQueryBoundP
          (MultiUser.parsedReadback base req source I v parsed p ctx.issuerKey (encode n).val wire)
          (fun q => q.isLeft = true) (r+registeredSearchNativeReadCap base p) :=
        IsQueryBoundP.of_imp (fun _ _ => trivial) (parsedReadback_budget base I v parsed req source p
          ctx.issuerKey (encode n).val wire r (registeredSearchNativeReadCap base p) (sourceBound _ _ _)
          (registeredVerifierReads_publicBudget base.pedersen v parsed))
      have shakeBound : IsQueryBoundP
          (registeredRow base I v parsed req source p ctx.issuerKey (encode n).val (wallet ctx.walletState n))
          asksShake (h+2*r+1) :=
        registeredRow_shakeBudget base I v parsed req source p ctx.issuerKey (encode n).val
          (wallet ctx.walletState n) h r (walletShake_fromPublic _ h (walletBound _ _))
          (fun wire => IsQueryBoundP.of_imp (fun _ _ => trivial) (sourceBound _ _ wire))
      exact registeredSearchReport_miss base I v parsed req source keys p fits check ctx.issuerKey (encode n).val
        (wallet ctx.walletState n) S T U V st.1.1.1.2 st.1.1.2 st.1.2 st.2 fitI live.1
        qWallet (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs
        (fun sh => nativeWallet_signedSeedBudget (wallet ctx.walletState n) sh h s (walletBound _ _) (signBound _ _))
        readBound shakeBound
  have search := physicalSearch_afterPrefix base p fits check start finish S T U V qPre
    (registeredSearchRowsSHA base p S T U V h s r) pins
    (registeredSearchSetupRaw_budget base I schema choose pre (Nonce := Nonce) keys logs qKeys qIssue keyBound issueBound)
    (fun st _ => registeredSearchAfter_budget base I v parsed req source schema wallet encode keys p
      S T U V h s r st walletBound signBound sourceBound) loss conditional
  have prior := registeredNativePriorPinGame_le base I req source v parsed schema choose pre wallet encode keys logs
    p S T U V tail addresses encodeInj sameNonce pairing bp2 fitI qKeys qIssue h s r
    keyBound issueBound walletBound signBound sourceBound ν point
  have erase := (registeredSearchExperiment_rows base I v parsed req source schema choose pre wallet encode
    keys logs p S T U V).prEvent_eq (fun rows => rowsSearchMiss base p fits check rows S T U V)
  rw [prEvent_map] at erase
  rw [erase]
  refine search.trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  simpa only [pins, start, finish, registeredSearchPinProjection] using prior

/-- Sample the honest registration keys and run the complete physical search
experiment with both flags and the original row output. -/
noncomputable def registeredSearchRun (logs : Logs honest) (p : Profile)
    (S T U V : Nat) : ProbComp Report := do
  let keys ← sampleHonestKeys honest
  Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (registeredSearchExperiment base I v parsed req source schema choose pre wallet encode keys logs p S T U V)
    (fun _ => none)

/-- Sampling the genuine honest key vector preserves the explicit search
bound when the same budgets apply to every generated registry. -/
theorem registeredSearchRun_miss_le (logs : Logs honest)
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
    Pr{let z ← registeredSearchRun base I v parsed req source schema choose pre wallet encode logs p S T U V}[
      rowsSearchMiss base p fits check z.1 S T U V] ≤
      registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))) +
      ((Q * (Q - 1) / 2 : Nat) : ENNReal) * (2 * (2^256 : ENNReal)⁻¹) := by
  intro qPre qOriginal Q
  unfold registeredSearchRun
  apply prEvent_bind_le_of_forall_le
  intro keys
  exact registeredSearchExperiment_miss_le base I v parsed req source schema choose pre wallet encode
    keys logs p fits fitI check S T U V tail addresses encodeInj sameNonce pairing bp2 qKeys qIssue h s r ht hx hb hs
    (keyBound _) issueBound walletBound signBound sourceBound ν point

end DeviceBinding.AnonymousEnrollment.Search
