-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchRegisteredLoss
import DeviceBinding.AnonymousEagerFamilySlice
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

/-- Inspect the tagged public schedule and the two directly parsed XMD
preimages at the indicated field trial. -/
def rowsFieldCollision (p : Profile) (table : ByteArray → BindingDigest) (c : Center) (a : Obs)
    (rows : List (LayoutRow base × WalletLog honest)) (S T U V : Nat) : Prop :=
  ∃ (r : Option (PARoles p)) (i : Fin U) (row : LayoutRow base × WalletLog honest) (b : Obs),
    let role := r.map (scheduledRound p)
    ((.inr (.inr (.inr (.inl (c.binding,role,i)))) : PhaseIndex limbs S T U V),row) ∈ taggedRows p c rows ∧ row.1.parsed = some b ∧
      collideAt table (b0Key (roleInput role a.binding) (roleDST role)) (b0Key (roleInput role b.binding) (roleDST role))

/-- The measured physical loss inspects the actual oldest row, every
designated scan, and the complete row list from the running native wallet. -/
def rowsAuxLoss (p : Profile) (cache : SharedShaXmd.Cache) (table : ByteArray → BindingDigest)
    (rows : List (LayoutRow base × WalletLog honest)) (S T U V : Nat) : Prop :=
  ∃ (original : LayoutRow base × WalletLog honest) (c : Center) (a : Obs), rows.getLast? = some original ∧ rowCenter base original = some c ∧
    original.1.parsed = some a ∧ check a = true ∧
    (∀ (j : Fin limbs) (t : Fin base.transfer.reps), cache (transferAddress c.binding j t) = none) ∧
    (∀ r : Option (PARoles p), let k := r.map (scheduledRound p)
      cache (firstAddress table (roleInput k c.binding) (roleDST k)) = none) ∧
    cache (blockKey c.bbsSeed.val 1 bbsTag) = none ∧ ¬ rowsFieldCollision base p table c a rows S T U V ∧
    (∀ z, pickRegistered base p fits check S T U V rows = some z → z.auxMiss)

private theorem actualLast {Q E : Type} (F : Q → E) (pick : Nat → List E → Q) (m j : Nat)
    (newer : List E) (e : E) :
    (evalCollect F pick m j (newer ++ [e])).getLast? = some e := by
  induction m generalizing j newer with
  | zero => simp [evalCollect]
  | succ m ih => exact ih (j+1) (F (pick j (newer ++ [e])) :: newer)

private theorem actualLoss (words : Fin S → Prefix128) (tab : Key honest → Reply)
    (client : OracleComp (WalletClient honest) ByteArray)
    (family : PhysicalPhaseCoins limbs base.transfer.reps S T U V → LayoutRow base × WalletLog honest)
    (qWallet qRead ht hx hb : Nat)
    (hw : IsQueryBoundP (simulateQ (nativeAt shake) client) (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead) (fitI : limbs*base.transfer.reps ≤ 65536) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let tables := phaseTable cache outside words
    let P := registeredRow base I v parsed req source p pk nonce client
    family ∈ support (fixedTape.eagerTable (fun x =>
      signedPass (tables x) tab (simulateQ (nativeAt shake) ((phase words x.2).wallet P)))) →
    Pr{let x ← samplePartnerCoins limbs base.transfer.reps T U V}[
      let rows := evalCollect (fun j => family (x,j)) (selectOriginal (limbs := limbs) (rowCenter base) p S T U V)
        (passCount p limbs S T U V) 0 []
      rowsAuxLoss base fits check p cache (fillSHA cache (originalPartnerTable cache outside x)) rows S T U V ] ≤
      deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V := by
  intro cache tables P hf
  have bound := registeredPicks_miss base I v parsed req source p pk nonce shake reads fits fitI outside check
    words tab client family qWallet qRead ht hx hb hw hr hf
  apply (prEvent_mono _ _ _ ?_).trans bound
  rintro x ⟨original,c,a,old,hc,ha,valid,freshT,freshF,freshB,clean,miss⟩
  let report := fun j => family (x,j)
  let pick := selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V
  have last : (evalCollect report pick (passCount p limbs S T U V) 0 []).getLast? = some (report (.inl ())) := by
    unfold passCount
    rw [Nat.one_add]
    exact actualLast report pick _ 1 [] _
  have origEq : original = report (.inl ()) := Option.some.inj (old.symm.trans last)
  subst original
  refine ⟨c,a,hc,ha,valid,freshT,freshF,freshB,?_,miss⟩
  rintro ⟨r,i,b,hit,coll⟩
  apply clean
  let q := (.inr (.inr (.inr (.inl (c.binding,r.map (scheduledRound p),i)))) : Ix)
  refine ⟨r,i,report q,b,?_,hit,coll⟩
  have size : (choices (limbs := limbs) p S T U V c).length+1 = passCount p limbs S T U V := by
    rw [choices_length]
    cases p <;> unfold passCount <;> simp only <;> omega
  rw [← size,taggedRows_exact report (rowCenter base) p c hc]
  exact List.mem_map.mpr ⟨q,mem_fieldChoice p c r i,rfl⟩

private theorem coupleRows {X F Y : Type} (coins : ProbComp X) (families : ProbComp F)
    (report : F → X → Y) (actual : X → ProbComp Y)
    (slice : ∀ x, (fun f => report f x) <$> families =ᵈ actual x) :
    (coins >>= fun x => Prod.mk x <$> actual x) =ᵈ
      (families >>= fun f => (fun x => (x,report f x)) <$> coins) := by
  have swap := OracleComp.EvalDistEq.bind_bind_swap families coins (fun f x => (pure (x,report f x) : ProbComp (X × Y)))
  simp only [bind_pure_comp] at swap
  refine EvalDistEq.trans ?_ swap.symm
  apply _root_.EvalDistEq.bind_right
  intro x
  simpa only [Functor.map_map,Function.comp_apply] using (slice x).symm.map (Prod.mk x)

include indexFits in
/-- The physical registered native run samples real per-device signatures,
the shared lazy SHAKE replies, and its own tape. The table for each sampled
partner world is the prefix-conditioned physical SHA with actual trial
addresses. The event is computed entirely from the returned rows, the
prior SHA reads and the current original SHA evaluations. -/
theorem registeredRun_auxMiss (words : Fin S → Prefix128) (keys : Fin honest → EnrollmentSecret)
    (client : OracleComp (WalletClient honest) ByteArray) (initial : LocalShakeCache)
    (logs : PartnerCoins limbs base.transfer.reps T U V → Logs honest)
    (qWallet qRead ht hx hb : Nat)
    (hw : ∀ shake, IsQueryBoundP (simulateQ (nativeAt shake) client) (fun t => signedSeedCost t = true) qWallet)
    (hr : ∀ wire, IsQueryBoundP (MultiUser.parsedReadback base req source I v parsed p pk nonce wire)
      (fun t => Sum.isLeft t = true) qRead) :
    let cache := fun k => PrefixHashRead.shaAt k reads
    let H := partnerSHA cache outside (n := limbs) (reps := base.transfer.reps) (T := T) (U := U) (V := V)
    let coins := samplePartnerCoins limbs base.transfer.reps T U V
    let actual := fun x => (fun z => z.1.1.1) <$> MultiUser.DigestSigning.fixedRun (H x) keys (compiled
      (registeredRows base I v parsed req source p pk nonce client S T U V words initial) (fun _ => none)) (logs x)
    Pr{let result ← (do let x ← coins
                        Prod.mk x <$> actual x)}[
      rowsAuxLoss base fits check p cache (fillSHA cache (originalPartnerTable cache outside result.1)) result.2 S T U V ] ≤
      deviceSearchAllowance limbs base.transfer.reps base.transfer.bc (qWallet+qRead) (Fintype.card (PARoles p)) ht hx T U +
        bbsAllowance (qWallet+qRead) hb V := by
  intro cache H coins actual
  let P := registeredRow base I v parsed req source p pk nonce client
  let pick := selectOriginal (limbs := limbs) (rowCenter base (honest := honest)) p S T U V
  obtain ⟨addrs,shakes,law⟩ := registeredRows_eagerFamily_common base I v parsed req source H keys p pk nonce client S T U V words initial logs
  let families := do
    let s ← Signing.Table.prefill (draw keys) addrs (fun _ => none)
    let t ← Signing.Table.prefill (fun _ => $ᵗ Prefix128) (shakes s) initial
    fixedTape.eagerTable (fun y : PhysicalPhaseCoins limbs base.transfer.reps S T U V =>
      signedPass (phaseTable cache outside words y) (fun k => (s k).getD none)
        (simulateQ (nativeAt (fun k => (t k).getD 0)) ((phase words y.2).wallet P)))
  let reportRows := fun (F : PhysicalPhaseCoins limbs base.transfer.reps S T U V → LayoutRow base × WalletLog honest)
    (x : PartnerCoins limbs base.transfer.reps T U V) => evalCollect (fun q => F (x,q)) pick (passCount p limbs S T U V) 0 []
  have slice (x : PartnerCoins limbs base.transfer.reps T U V) :
      (fun F => reportRows F x) <$> families =ᵈ actual x := law x
  have swap : (coins >>= fun x => Prod.mk x <$> actual x) =ᵈ
      (families >>= fun F => (fun x => (x,reportRows F x)) <$> coins) :=
    coupleRows coins families reportRows actual slice
  rw [swap.prEvent_eq]
  unfold families
  simp only [bind_assoc]
  apply prEvent_bind_le_of_forall_le
  intro s
  apply prEvent_bind_le_of_forall_le
  intro t
  apply prEvent_bind_le_of_forall_le_of_support
  intro F hf
  rw [prEvent_map]
  exact actualLoss base I v parsed req source p pk nonce _ reads fits outside check words _ client F
    qWallet qRead ht hx hb (hw _) hr indexFits hf

end DeviceBinding.AnonymousEnrollment.Search
