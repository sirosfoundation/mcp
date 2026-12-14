-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerPinTransfer

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime.JointRegistration
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary ENNReal
open scoped Classical
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024

namespace Staged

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

/-- The actual registered row projection before the two analytical probes. -/
def rowsProgram (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) : OracleComp Raw (List Row) :=
  registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs >>=
    registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V

local notation "Rows" => rowsProgram base I v parsed req source schema choose pre wallet encode

def fieldProbe (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) : OracleComp Raw Bool :=
  Prod.snd <$> registeredFieldB0Report base (Rows keys logs p S T U V) id p S T U V

local notation "Probe" => fieldProbe base I v parsed req source schema choose pre wallet encode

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

theorem probe_budget (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat)
    (qKeys qIssue h s r : Nat)
    (keyBound : IsQueryBoundP (choose (honestPublicKey ∘ keys)) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => publicCost q = true) h)
    (signBound : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s)
    (sourceBound : ∀ pk n wire, IsQueryBoundP (source p pk (encode n).val wire) (fun _ => True) r) :
    IsQueryBoundP (Probe keys logs p S T U V) rawShaQuery
      ((qKeys + qIssue + registeredSearchRowsSHA base p S T U V h s r) + registeredFieldB0Extra p U) := by
  rw [fieldProbe,isQueryBoundP_map_iff]
  apply registeredFieldB0Report_budget
  exact isQueryBoundP_bind
    (registeredSearchSetupRaw_budget base I schema choose pre (Nonce := Nonce) keys logs qKeys qIssue keyBound issueBound)
    (fun st _ => registeredSearchAfter_budget base I v parsed req source schema wallet encode keys p
      S T U V h s r st walletBound signBound sourceBound)

theorem probe_collision (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) (initial : Cache) (z : Bool × Cache)
    (seen : z ∈ support (runPublic (Probe keys logs p S T U V) initial)) (bad : z.1 = true) :
    RepresentativeCacheCollision z.2 := by
  simp only [fieldProbe, registeredFieldB0Report, runPublic, simulateQ_map, StateT.run_map,
    simulateQ_bind, StateT.run_bind] at seen
  rw [support_map] at seen
  obtain ⟨w,hw,rfl⟩ := seen
  rw [mem_support_bind_iff] at hw
  obtain ⟨⟨_,before⟩,_,hr⟩ := hw
  rw [support_map] at hr
  obtain ⟨result,hh,rfl⟩ := hr
  exact readFieldB0Pairs_collision _ before result hh bad

private theorem avgSearch {B A : Type} (draw : ProbComp B) (report : B → ProbComp (A × Bool))
    (pins : B → ProbComp Bool) (miss : A → Prop) (loss : ENNReal)
    (bound : ∀ b ∈ support draw, Pr{let z ← report b}[miss z.1] ≤ loss +
      Pr{let x ← pins b}[x = true] + Pr{let z ← report b}[z.2 = true]) :
    Pr{let z ← draw >>= report}[miss z.1] ≤ loss +
      Pr{let x ← draw >>= pins}[x = true] + Pr{let z ← draw >>= report}[z.2 = true] := by
  let _ : MeasurableSpace B := ⊤
  simp only [prEvent_bind_eq_lintegral_of_discrete]
  refine (MeasureTheory.lintegral_mono_ae (ae_evalDist_of_forall_mem_support draw bound)).trans ?_
  rw [MeasureTheory.lintegral_add_left (by intro a _; exact trivial),MeasureTheory.lintegral_add_left measurable_const,
    MeasureTheory.lintegral_const]
  exact add_le_add (add_le_add (mul_le_of_le_one_right' (evalDist_apply_univ_le_one draw)) le_rfl) le_rfl

private theorem pinProjection (prior : List PrefixHashRead) (initial : Cache) (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
    (p : Profile) (S T U V : Nat) :
    (runPublic (registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs) initial >>= fun st =>
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V st.1 >>=
          registeredPriorPinProbe base p (st.1.1.1.2 ++ prior)) st.2) =
      ExtendedPin.probe base I req source v parsed schema choose pre wallet encode prior initial keys logs p S T U V := by
  unfold ExtendedPin.probe registeredSearchSetupRaw
  apply bind_congr
  intro st
  unfold registeredSearchAfter
  rcases st.1.1.1.1 with _ | ⟨ctx,n⟩
  · rfl
  · rfl

/-- No empty-table assumption. Separate the physical collision event,
which must be charged on the single execution including setup. -/
theorem miss (prior : List PrefixHashRead) (initial : Cache)
    (ok : PrefixCacheAgrees prior initial (fun _ => none)) (keys : Fin honest → EnrollmentSecret) (logs : Logs honest)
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
    let qPre := qKeys + qIssue + prior.length
    let qOriginal := 3*h + s + r + 3 + fieldRoleCount p
    Pr{let rows ← Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (Rows keys logs p S T U V) initial}[rowsSearchMiss base p fits check rows S T U V] ≤
      registeredSearchSamplingLoss base p (3*h+s) (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V +
      ((qPre : ENNReal) * ν + ((qPre : ENNReal) * ν + (qOriginal : ENNReal) *
        (((9 * qPre : Nat) : ENNReal) / (2 ^ 256 : ENNReal)))) +
      Pr{let flag ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (Probe keys logs p S T U V) initial)}[flag = true] := by
  intro qPre qOriginal
  let qWallet := 3*h+s
  let start := registeredSearchSetupRaw base I schema choose pre (Nonce := Nonce) keys logs
  let finish : Stage → OracleComp Raw (List Row) := registeredSearchAfter base I v parsed req source schema wallet encode keys p S T U V
  let pins := fun st : Stage × Cache => Signing.Table.run (fun _ => $ᵗ BindingDigest)
    (finish st.1 >>= registeredPriorPinProbe base p (st.1.1.1.2 ++ prior)) st.2
  let loss := registeredSearchSamplingLoss base p qWallet (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs S T U V
  have conditional (st : Stage × Cache) (seen : st ∈ support (runPublic start initial)) :
      let draw := Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (finish st.1) id p S T U V) st.2
      Pr{let z ← draw}[rowsSearchMiss base p fits check z.1 S T U V] ≤
        loss + Pr{let pin ← pins st}[pin = true] + Pr{let z ← draw}[z.2 = true] := by
    have fieldLaw := registeredSearchReport_field base (finish st.1) p S T U V (st.1.1.1.2 ++ prior) st.2
    have priorLaw := registeredSearchReport_prior base (finish st.1) p S T U V (st.1.1.1.2 ++ prior) st.2
    intro draw
    rw [← fieldLaw.prEvent_eq (fun z => rowsSearchMiss base p fits check z.1 S T U V),prEvent_map,
      ← fieldLaw.prEvent_eq (fun z => z.2 = true),prEvent_map]
    change _ ≤ loss + Pr{let pin ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
      (finish st.1 >>= registeredPriorPinProbe base p (st.1.1.1.2 ++ prior)) st.2)}[pin = true] + _
    rw [← priorLaw.prEvent_eq (fun flag => flag = true),prEvent_map]
    have live := registered_live I schema choose pre (Nonce := Nonce)
      (honestPublicKey ∘ keys) keys logs prior initial ok seen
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
        (wallet ctx.walletState n) S T U V (st.1.1.1.2 ++ prior) st.1.1.2 st.1.2 st.2 fitI live.1
        qWallet (r+registeredSearchNativeReadCap base p) (h+2*r+1) ht hx hb hs
        (fun sh => nativeWallet_signedSeedBudget (wallet ctx.walletState n) sh h s (walletBound _ _) (signBound _ _))
        readBound shakeBound
  have pinBound := ExtendedPin.probe_bound base I req source v parsed schema choose pre wallet encode
    prior initial ok keys logs p S T U V tail addresses encodeInj sameNonce pairing bp2 fitI
    qKeys qIssue h s r keyBound issueBound walletBound signBound sourceBound ν point
  rw [← pinProjection base I v parsed req source schema choose pre wallet encode prior initial keys logs
    p S T U V] at pinBound
  have erase := (registeredFieldB0Report_erases base p (start >>= finish) id initial S T U V).prEvent_eq
    (fun rows => rowsSearchMiss base p fits check rows S T U V)
  rw [prEvent_map,registeredFieldB0Report_afterPrefix] at erase
  have probe : Signing.Table.run (fun _ => $ᵗ BindingDigest) (Probe keys logs p S T U V) initial =
      Prod.snd <$> Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (registeredFieldB0Report base (start >>= finish) id p S T U V) initial := by
    simp only [fieldProbe,Signing.Table.run,simulateQ_map,StateT.run_map,Functor.map_map]
    rfl
  change Pr{let rows ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (start >>= finish) initial}[
    rowsSearchMiss base p fits check rows S T U V] ≤ _
  rw [← erase,probe,prEvent_map,registeredFieldB0Report_afterPrefix]
  exact (avgSearch _ _ pins (fun rows => rowsSearchMiss base p fits check rows S T U V) loss conditional).trans
    (add_le_add (add_le_add le_rfl pinBound) le_rfl)

end Staged

end
end DeviceBinding.AnonymousEnrollment.Search.Runtime.JointRegistration
