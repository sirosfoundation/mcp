-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchNativeShakeRun
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open MultiUser
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open SharedShaReplay.ShakeFork.Counting SharedShaReplay.AuxiliaryTrials MultiUser.DigestSigning
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 1024
variable {A : Type} {L limbs coreCount S T U V honest : Nat}
variable (base : BbsEphRequest limbs coreCount L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (MultiUser.SelectedOutput base) limbs coreCount L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (source : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
local notation "Obs" => InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps
local notation "Ix" => PhaseIndex limbs S T U V
variable (p : Profile) (pk : I.PK) (nonce : ByteArray) (shake : ByteArray → Prefix128) (wallet : OracleComp (MultiUser.Ports honest) ByteArray)
variable (tape : TapeState) (reply : DigestReplies honest) (reads : List PrefixHashRead)
variable (fits : base.transfer.bc ≤ 256) (indexFits : limbs*base.transfer.reps ≤ 65536)
variable (outside : ByteArray → BindingDigest) (check : InnerDigestNative.Observation (MultiUser.SelectedOutput base) limbs base.transfer.reps → Bool)
variable (s : SeedTable) (w : World limbs base.transfer.reps) (xs : SearchCoins base.transfer.reps T U)

local notation "Row" => LayoutRow base × WalletLog honest

/-- One measured all-site loss on the actual native registered schedule.
SHAKE eligibility uses the earlier physical SHAKE cache. Auxiliary eligibility
uses the retained original's three classes of selected SHA cells, including
the BBS seed, and excludes the explicitly observed XMD B0 collision. -/
theorem registeredRun_allMiss (keys : Fin honest → EnrollmentSecret)
    (client : OracleComp (WalletClient honest) ByteArray) (initial : LocalShakeCache)
    (logs : PartnerCoins limbs base.transfer.reps T U V → Logs honest)
    (qWallet qRead qShake ht hx hb hs : Nat)
    (hw : ∀ shake, IsQueryBoundP (simulateQ (nativeAt shake) client) (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead)
    (hshake : IsQueryBoundP (registeredRow base I v parsed req source p pk nonce client) asksShake qShake)
    (fitI : limbs*base.transfer.reps ≤ 65536) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let H := partnerSHA cache outside (n := limbs) (reps := base.transfer.reps) (T := T) (U := U) (V := V)
    let coins := samplePartnerCoins limbs base.transfer.reps T U V
    let actual := fun x (xs : Fin S → Prefix128) => (fun z => z.1.1.1) <$> MultiUser.DigestSigning.fixedRun (H x) keys (compiled
      (registeredRows base I v parsed req source p pk nonce client S T U V xs initial) (fun _ => none)) (logs x)
    Pr{let z ← (do let x ← coins
                   let xs ← $ᵗ (Fin S → Prefix128)
                   Prod.mk x <$> actual x xs)}[
      rowsShakeLoss base p fits check (initial ∘ ShakeProjection.address) z.2 S T U V ∨
      rowsAuxLoss base fits check p cache (fillSHA cache (originalPartnerTable cache outside z.1)) z.2 S T U V ] ≤
      ((((qShake+1) * (1+hs) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) + searchTail (Fintype.card Prefix128) hs S) +
      (deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V) := by
  intro cache H coins actual
  let trials := ($ᵗ (Fin S → Prefix128) : ProbComp _)
  let act := fun x xs => Prod.mk x <$> actual x xs
  let exp := coins >>= fun x => trials >>= act x
  let shakeEvent := fun z : PartnerCoins limbs base.transfer.reps T U V × List Row =>
    rowsShakeLoss base p fits check (initial ∘ ShakeProjection.address) z.2 S T U V
  let auxEvent := fun z : PartnerCoins limbs base.transfer.reps T U V × List Row =>
    rowsAuxLoss base fits check p cache (fillSHA cache (originalPartnerTable cache outside z.1)) z.2 S T U V
  refine (prEvent_or_le exp shakeEvent auxEvent).trans (add_le_add ?_ ?_)
  · unfold exp
    apply prEvent_bind_le_of_forall_le
    intro x
    have project : (trials >>= act x) = Prod.mk x <$> (trials >>= actual x) := by rw [map_bind]
    rw [project,prEvent_map]
    exact registeredRun_shakeMiss base I v parsed req source p pk nonce fits check (H x) keys client initial (logs x)
      qShake hs hshake
  · have swap := OracleComp.EvalDistEq.bind_bind_swap coins trials act
    rw [show exp = _ from rfl,swap.prEvent_eq auxEvent]
    apply prEvent_bind_le_of_forall_le
    intro xs
    exact registeredRun_auxMiss base I v parsed req source p pk nonce reads fits fitI outside check xs keys client initial logs
      qWallet qRead ht hx hb hw hr

end DeviceBinding.AnonymousEnrollment.Search
