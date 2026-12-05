-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RegisteredAccountGames
import DeviceBinding.ProvisionedMultiEnrollmentAuthenticationNumeric

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTransfer AuxiliaryTrials Rewinding
open CanonicalFourSlot Socket MultiEnrollmentPreNonce ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

local notation "Account" => BLSScalar × Nat
variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable {Id : Account → Type}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable (registry : ∀ d, PresentationEnrollmentRegistry (Id d) L cfg.bx limbs) (pg : PedGens G1)
local notation "Obs" O => InnerDigestNative.Observation O limbs cfg.reps

/-- The selected collision allowance charges the six actual account and
issuer-domain queries, with the one saved schema reply on the same table. -/
noncomputable def registeredAccountCollisionLoss (limbs cost roles T U V : Nat) : ℝ≥0∞ :=
  ((2 + limbs*(T+1)*2 + (roles+1)*(U+1)*3 : Nat) : ℝ≥0∞) *
    ((((4*cost+11) * (4*cost+12) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)) +
  V * ((((4*cost+9) * (4*cost+10) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹))

/-- The six named games use the two original XMD results before issuing or
replaying any credentials. -/
noncomputable def registeredAccountTrials [DecidableEq G1] [DecidableEq Tom]
    (word payload : ByteArray) (keys : Finset ByteArray) (issuers : Account → Issuer BLSScalar G1 L)
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id d) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : Account → State → Nonce → P256Point → OracleComp Client Out)
    (fallback : ByteArray) (T U V : Nat) (sg : SigGens G1 L)
    (seed : ProvisionedEnrollmentSeed limbs cfg.reps) : ProvisionedEnrollmentTrials :=
  let draw := $ᵗ (↥keys → BindingDigest)
  let outside := fun x : ↥keys → BindingDigest => ProvisionedEnrollmentSeed.exterior (some seed) (bbsOutsideBytes x)
  let domain := fun x => run (registeredAccountRead word payload) (outside x)
  let recovery := fun x => routedRecoveryGamesAtExterior (profile := profile) pg (v (domain x)) (parsed (domain x))
    encodeNonce GT HT valid schemaWidth (outside x) secret sh (Fin.elim0 : Fin 0 → Fin L) []
    (multiEnrollmentCaller (registry (domain x)) (issuers (domain x)) (pre (domain x))) (wallet (domain x)) fallback T U V
  let bbs := fun x => registeredAccountGames (profile := profile) registry issuers pre pg word payload v parsed encodeNonce
    GT HT valid schemaWidth secret sh wallet T U V sg (outside x)
  ⟨⟨draw >>= fun x => (recovery x).strong,
    draw >>= fun x => (recovery x).tomRelation,
    draw >>= fun x => (recovery x).deviceRelation,
    draw >>= fun x => (bbs x).forge,
    draw >>= fun x => (bbs x).key,
    draw >>= fun x => (bbs x).relation⟩,
   draw >>= fun x => (recovery x).hashBad⟩

private theorem registeredAccountSource_le_padded
    (word payload : ByteArray) (pad : Fin 2 → ByteArray) (issuers : Account → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → (Obs Out) × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (secret : P256Scalar) (sh : ByteArray → Prefix128)
    (pre : ∀ d, Pre (Id := Id d) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : Account → State → Nonce → P256Point → OracleComp Client Out) (initial : Cache)
    (point : ∀ d k n table shake o l,
      (∀ key digest, initial key = some digest → table key = digest) → d = run (registeredAccountRead word payload) table →
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d n) table shake (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table shake (originalParsed d n) o,l))
    (sound : ∀ d k n table shake o l m,
      (∀ key digest, initial key = some digest → table key = digest) → d = run (registeredAccountRead word payload) table →
      evalVerifierReads table shake (read d ((issuers d).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table shake (originalParsed d n) o,l) = true) :
    let source := registeredAccountSource (cfg := cfg) registry issuers pre word payload read secret sh wallet
    let padded := provisionRegisteredAccount word payload fun d =>
      multiEnrolledRawScore (profile := profile) (registry d) pg (v d) (parsed d) encodeNonce GT HT valid schemaWidth
        secret sh (pre d) (fun st n Q => padWallet pad (wallet d st n Q)) []
    adv (Prod.fst <$> runPublic source initial) ≤ adv (Prod.fst <$> runPublic padded initial) := by
  intro source padded
  apply lazy_adv_mono_of_fixed_from source padded initial
  intro table known
  simp only [adv, source, padded, registeredAccountSource, provisionRegisteredAccount_fixed, simulateQ_bind,
    multiEnrolledReadVerifier, multiEnrolledRawScore, withMultiEnrollment, Signing.simulateQ_fixed_liftCoins]
  apply prEvent_bind_mono_of_forall_le
  intro k
  apply prEvent_bind_mono_of_forall_le
  intro z
  let d := run (registeredAccountRead word payload) table
  let originalWallet := wallet d z.1.1 z.2 (secret • p256Generator)
  have law := originalRawScore_pad (profile := profile) pg pad (original d z.2) (v d z.2)
    (originalParsed d z.2) (parsed d z.2) originalWallet secret sh [] (selected d k z.2)
    (registeredScore (profile := profile) pg (v d z.2) GT HT valid k schemaWidth (encodeNonce z.2))
    table (fun shake o l => point d k z.2 table shake o l known rfl)
  change _ ≤ adv (simulateQ (Signing.Table.fixed table) (originalRawScore (profile := profile) pg (v d z.2)
    secret sh (parsed d z.2) (padWallet pad originalWallet) []
    (registeredScore (profile := profile) pg (v d z.2) GT HT valid k schemaWidth (encodeNonce z.2))))
  rw [law]
  exact originalReadVerifier_le_score_fixed (profile := profile) pg (original d z.2) (originalParsed d z.2)
    originalWallet secret sh [] _ (selected d k z.2) table (fun shake o l m => sound d k z.2 table shake o l m known rfl)

/-- The actual registered byte-label reader, with six named games and the
numeric collision allowance. Other enrollment keys and labels remain available
through the same issuing key and complete successful log. -/
theorem registered_account_read_authentication_numeric [DecidableEq G1] [DecidableEq Tom]
    (word payload : ByteArray) (pad : Fin 2 → ByteArray) (fits : limbs*cfg.reps ≤ 65536)
    (issuers : Account → Issuer BLSScalar G1 L)
    (original : ∀ d, Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg (issuers d) pg)
    (originalParsed : ∀ d n, ParsedBindingTail pg (original d n))
    (v : ∀ d, Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg (issuers d) pg)
    (parsed : ∀ d n, ParsedBindingTail pg (v d n)) (encodeNonce : Nonce → ByteArray)
    (read : ∀ d, (issuers d).PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (selected : ∀ d, (issuers d).K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (sh : ByteArray → Prefix128)
    (target : ∀ d, Id d) (separates : ∀ d, (registry d).Separates (target d))
    (publicKey : ∀ d, (registry d).publicKey (target d) = secret • p256Generator)
    (pre : ∀ d, Pre (Id := Id d) (G1 := G1) (L := L) (State := State) (issuers d).PK)
    (wallet : Account → State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ d st n, IsQueryBoundP (wallet d st n (secret • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ d st n, PFunctor.FreeM.IsChargeBound (wallet d st n (secret • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ d st n, IsQueryBoundP (wallet d st n (secret • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ d n, (v d n).core.sg = sg)
    (domOK : ∀ d n o, let w := v d n
      w.ok o = true → w.core.domain ((w.scalar 0).statement o) = (issuers d).dom (w.core.pk ((w.scalar 0).statement o)))
    (coreDecoded : ∀ d n o, let w := v d n
      w.ok o = true → w.core.commitments ((w.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded w.codec (w.device.statement o)).coreCommitments)
    (positions : ∀ d k n o, let w := v d n
      w.ok o = true → w.core.pk ((w.scalar 0).statement o) = (issuers d).pk k →
      ∃ len : (w.core.committedIndexes ((w.scalar 0).statement o)).length = coreCount,
        ∀ j, (w.core.committedIndexes ((w.scalar 0).statement o))[(w.codec.request.corePosition j).val]'
          (by simpa only [len] using (w.codec.request.corePosition j).isLt) = (registry d).deviceIndex j)
    (checkedSelector : ∀ d n o, let w := v d n
      w.ok o = true → ((registry d).selectorIndex, (registry d).selector (target d)) ∈ w.core.disclosed ((w.scalar 0).statement o))
    (framed : ∀ d k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ salt m hn, innerMessage pg (v d n) o.1.output = deviceMessageAddress salt m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (seed : ProvisionedEnrollmentSeed limbs cfg.reps)
    (point : ∀ d k n table sh o l,
      (∀ key digest, ProvisionedEnrollmentSeed.cache (some seed) key = some digest → table key = digest) →
      d = run (registeredAccountRead word payload) table →
      registeredScore (profile := profile) pg (v d n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (v d n) table sh (parsed d n) (o,padAnswer table pad),l) =
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l))
    (sound : ∀ d k n table sh o l m,
      (∀ key digest, ProvisionedEnrollmentSeed.cache (some seed) key = some digest → table key = digest) →
      d = run (registeredAccountRead word payload) table →
      evalVerifierReads table sh (read d ((issuers d).pk k) n o) = some m → Signing.MessageFresh l m →
      selected d k n (fixedObservation (profile := profile) pg (original d n) table sh (originalParsed d n) o,l) = true) :
    let actual := registeredAccountSource (cfg := cfg) registry issuers pre word payload read secret sh wallet
    let p := (adv (Prod.fst <$> runPublic actual (ProvisionedEnrollmentSeed.cache (some seed)))).toReal
    let P := fun d st n Q => padWallet pad (wallet d st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let g := registeredAccountTrials (profile := profile) registry pg word payload keys issuers v parsed encodeNonce
      GT HT valid schemaWidth secret sh pre P fallback T U V sg seed
    let recoveryError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
      registeredAccountCollisionLoss limbs cost roles T U V
    let publicError := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer +
      publicError + p / (2^128 : Nat)) := by
  classical
  intro actual p P cost roles
  obtain ⟨ftAccept, law⟩ := registeredAccount_acceptance (profile := profile) registry issuers pre pg word payload fits
    v parsed encodeNonce GT HT valid schemaWidth secret sh P T U V sg (some seed)
  have included := registeredAccountSource_le_padded (profile := profile) registry pg word payload pad issuers
    original originalParsed v parsed encodeNonce read selected GT HT valid schemaWidth secret sh pre wallet
    (ProvisionedEnrollmentSeed.cache (some seed)) point sound
  let forwarded := fun d => multiEnrollmentCaller (registry d) (issuers d) (pre d)
  have hsha d st n : PFunctor.FreeM.IsChargeBound (P d st n (secret • p256Generator)) clientShaCharge (qH+6) :=
    padWallet_sha pad _ (shaBudget d st n)
  obtain ⟨ftCollision, collisions⟩ := routed_hashBad_after_setup_from_one (profile := profile) pg
    (registeredAccountRead word payload) 3 (registeredAccountRead_budget word payload) fits
    (registeredAccountRead_replay fits word payload) issuers v parsed encodeNonce GT HT valid schemaWidth
    secret sh (Fin.elim0 : Fin 0 → Fin L) [] forwarded P fallback (qH+6) T U V hsha
    seed.address seed.digest seed.outsideBbs seed.outsideDevice
  refine ⟨ftAccept ∪ ftCollision, fun keys incl => ?_⟩
  intro g recoveryError publicError
  let ext := $ᵗ (↥keys → BindingDigest)
  let outside := fun x : ↥keys → BindingDigest => ProvisionedEnrollmentSeed.exterior (some seed) (bbsOutsideBytes x)
  let domain := fun x => run (registeredAccountRead word payload) (outside x)
  let game := fun x => registeredAccountGames (profile := profile) registry issuers pre pg word payload v parsed encodeNonce
    GT HT valid schemaWidth secret sh P T U V sg (outside x)
  let recovery := fun x => routedRecoveryGamesAtExterior (profile := profile) pg (v (domain x)) (parsed (domain x))
    encodeNonce GT HT valid schemaWidth (outside x) secret sh (Fin.elim0 : Fin 0 → Fin L) []
    (forwarded (domain x)) (P (domain x)) fallback T U V
  let e := (adv (ext >>= fun x => (game x).accept)).toReal
  let kept := ext >>= fun x => (game x).kept
  have hshake d st n : IsQueryBoundP (P d st n (secret • p256Generator)) asksShake qG :=
    padWallet_shake pad _ (shakeBudget d st n)
  have quad : e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((adv kept).toReal + (adv g.named.issuerForge).toReal + (adv g.named.issuerKey).toReal +
       (adv g.named.bbsRelation).toReal + publicError + e / (2^128 : Nat)) := by
    change e^2 ≤ _ * ((adv kept).toReal + (adv (ext >>= fun x => (game x).forge)).toReal +
      (adv (ext >>= fun x => (game x).key)).toReal + (adv (ext >>= fun x => (game x).relation)).toReal +
      publicError + e / (2^128 : Nat))
    apply EnrollmentGames.average_four_rates ext game
    intro x _
    let d := domain x
    have fixed := multiEnrollment_registered_bound (profile := profile) pg (v d) (parsed d) encodeNonce fits GT HT valid
      schemaWidth (outside x) secret sh (registry d) (target d) (separates d) (publicKey d) (pre d) (P d) []
      (qH+6) qG (hsha d) (hshake d) ht hx T U hb V sg (hsg d) (domOK d) (coreDecoded d) (positions d)
      (checkedSelector d) (framed d)
    have drawLaw (k : (issuers d).K) :
        (fun z : (State × IssueLog (registry d)) × Nonce => ((z.1.1, messagesLog (registry d) z.1.2), z.2)) <$>
          MultiEnrollmentPreNonce.preNonceDraw (registry d) (issuers d) k (pre d) =
        CanonicalFourSlot.preNonceDraw (issuers d) k (secret • p256Generator) (Fin.elim0 : Fin 0 → Fin L) []
          (forwarded d) :=
      preNonceDraw_flatten_eq_standard (registry d) (issuers d) k (secret • p256Generator) (pre d) (Nonce := Nonce)
    have gameAt : game x = routedEnrollmentGames (profile := profile) pg (v d) (parsed d) encodeNonce GT HT valid
        schemaWidth (outside x) secret sh (Fin.elim0 : Fin 0 → Fin L) [] (forwarded d) (P d) [] T U V sg := rfl
    dsimp only at fixed
    simp only [adv, ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩, prEvent_ne_top _⟩)
      (prEvent_ne_top _), ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prEvent_ne_top _, prEvent_ne_top _⟩)
      (prEvent_ne_top _), ENNReal.toReal_add (prEvent_ne_top _) (prEvent_ne_top _)] at fixed
    simp only [gameAt, routedEnrollmentGames, adv, prEvent_map, decide_eq_true_eq, issuanceRun,
      ← drawLaw, bind_map_left, bind_assoc, pure_bind]
    simp only [cost, roles, publicError, selectedEnrollmentPublicError, add_assoc, bind_assoc, pure_bind] at fixed ⊢
    convert fixed using 1
    congr 3
    refine prEvent_bind_congr _ _ _ _ _ fun k => ?_
    refine prEvent_bind_congr _ _ _ _ _ fun z => ?_
    refine prEvent_bind_congr _ _ _ _ _ fun r => ?_
    rfl
  let replayLoss : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))
  have recover := averageRecoveryBound ext (fun x => (game x).kept) recovery replayLoss (fun x => by
    let d := domain x
    exact routed_kept_le_recovery_fixed_exterior (profile := profile) pg (v d) (parsed d) encodeNonce fits
      GT HT valid schemaWidth (outside x) secret nonzero sh (Fin.elim0 : Fin 0 → Fin L) []
      (forwarded d) (P d) fallback s T U V (fun st n => padWallet_sign pad _ (signBudget d st n)) (framed d) sg)
  have hashLe : adv g.hashBad ≤ registeredAccountCollisionLoss limbs cost roles T U V := by
    have counted := collisions keys (Finset.subset_union_right.trans incl)
    simpa only [g, registeredAccountTrials, ProvisionedEnrollmentSeed.exterior, roles, cost, forwarded,
      registeredAccountCollisionLoss, show ∀ cost : Nat, 4*cost+8+3 = 4*cost+11 by omega,
      show ∀ cost : Nat, 4*cost+9+3 = 4*cost+12 by omega, show ∀ cost : Nat, 4*cost+6+3 = 4*cost+9 by omega,
      show ∀ cost : Nat, 4*cost+7+3 = 4*cost+10 by omega] using counted
  have keepLe : adv kept ≤ g.named.recovery recoveryError := by
    have regroup (a b c d h : ℝ≥0∞) : (a + h) + (b + c) + d = a + b + c + (h + d) := by ac_rfl
    rw [regroup] at recover
    exact recover.trans (add_le_add le_rfl (add_le_add le_rfl hashLe))
  have clip : (adv kept).toReal ≤ (min 1 (g.named.recovery recoveryError)).toReal :=
    ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)) (le_min (prEvent_le_one _) keepLe)
  have sourceLe : p ≤ e := by
    have scored := (law keys (Finset.subset_union_left.trans incl)).prEvent_eq (· = true)
    exact ENNReal.toReal_mono (prEvent_ne_top _) (included.trans_eq scored.symm)
  have scoredBound : e^2 ≤ ((qG+1 : Nat) : ℝ) *
      ((min 1 (g.named.recovery recoveryError)).toReal + g.named.issuer + publicError + e / (2^128 : Nat)) := by
    refine quad.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold EnrollmentTrials.issuer
    simp only [add_assoc]
    gcongr
  exact authentication_bound_of_event_le ENNReal.toReal_nonneg sourceLe
    (by positivity : 0 ≤ ((qG+1 : Nat) : ℝ))
    (by unfold EnrollmentTrials.issuer publicError selectedEnrollmentPublicError; positivity) scoredBound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
