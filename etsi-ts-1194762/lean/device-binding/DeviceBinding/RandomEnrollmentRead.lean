-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.CanonicalEnrollment
import DeviceBinding.CanonicalKeyAverage
import DeviceBinding.EnrolledReadVerifier
import DeviceBinding.RandomEnrollmentAverage

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The nonzero secret sampled by the ordinary P-256 signing game. -/
abbrev EnrollmentSecret := {d : P256Scalar // d ≠ 0}

/-- Private sampling preserves the entire shared public SHA cache. -/
theorem runPublic_lift_draw {A : Type} (draw : ProbComp A) (table : Cache) :
    runPublic (liftComp draw Raw) table = (fun a => (a, table)) <$> draw := by
  unfold runPublic
  rw [OracleComp.liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.Table.impl (fun _ => $ᵗ BindingDigest))
    (liftM (Raw.query (.inl t)) : OracleComp Raw (unifSpec.Range t))).run st = _
  rw [simulateQ_spec_query]
  simp [Signing.Table.impl, StateT.run_lift]

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)

/-- Draw one uniform nonzero P-256 key and run the actual wallet and read-only verifier
with the ordinary lazy SHA table. The enrollment and wallet receive the resulting public key. -/
noncomputable def randomEnrolledReadProgram
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) : OracleComp Raw Bool := do
  let d ← liftComp (Signing.sampleSigningKey P256Scalar) Raw
  enrolledReadVerifier I read d.val outsideShake signedIndex
    (signingKeyEnrollment cfg.bx width d).issuedLimbs pre wallet []

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- Conditioning the ordinary run on its sampled secret gives the original enrolled verifier law. -/
theorem randomEnrolledReadProgram_eq
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (table : Cache) :
    (Prod.fst <$> runPublic (randomEnrolledReadProgram read width outsideShake signedIndex pre wallet) table) =
      (Signing.sampleSigningKey P256Scalar >>= fun d =>
        Prod.fst <$> runPublic (enrolledReadVerifier I read d.val outsideShake signedIndex
          (signingKeyEnrollment cfg.bx width d).issuedLimbs pre wallet []) table) := by
  have runBind {A B : Type} (oa : OracleComp Raw A) (next : A → OracleComp Raw B) :
      runPublic (oa >>= next) table = runPublic oa table >>= fun z => runPublic (next z.1) z.2 := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  rw [randomEnrolledReadProgram, runBind, runPublic_lift_draw, bind_map_left, map_bind]

/-- The exact six reductions used for one key in the selected read verifier bound. -/
noncomputable def selectedEnrollmentTrials [DecidableEq G1] [DecidableEq Tom]
    (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (keys : Finset ByteArray)
    (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (enrollment : DeviceEnrollment cfg.bx (secret • p256Generator)) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) : EnrollmentTrials :=
  let Z := IssuedSearchState (↥keys → BindingDigest) I.K State Nonce L
  let setup : ProbComp Z := publicIssuedState (I := I) keys (secret • p256Generator) signedIndex enrollment.issuedLimbs pre
  let run := fun (z : Z) => bbsCont (profile := profile) (T := T) (U := U) (V := V) pg verifier parsed
    (bbsOutsideBytes z.1) secret outsideShake wallet [] z.2.2.1.1 z.2.2.2
  let coeffs := fun (z : Z) => bbsRelationVectorsAt (profile := profile) pg verifier encodeNonce GT HT valid
    schemaWidth (bbsOutsideBytes z.1) secret z.2.1 z.2.2.2
  let strong := fun (z : Z) => registeredStrongDraw (profile := profile) pg (verifier z.2.2.2) GT HT valid
    z.2.1 schemaWidth (encodeNonce z.2.2.2) (bbsOutsideBytes z.1) outsideShake (parsed z.2.2.2)
    (wallet z.2.2.1.1 z.2.2.2) secret fallback
  let ext := $ᵗ (↥keys → BindingDigest)
  let game := fun x => registeredEnrollmentGames (profile := profile) pg verifier parsed encodeNonce GT HT valid
    schemaWidth (bbsOutsideBytes x) secret outsideShake enrollment signedIndex pre wallet [] T U V sg
  ⟨setup >>= strong,
   relExp [GT,HT] (setup >>= fun z => (fun r => (coeffs z r).1) <$> run z),
   relExp [pg.Y0,pg.Y1] (setup >>= fun z => (fun r => (coeffs z r).2) <$> run z),
   ext >>= fun x => (game x).forge,
   ext >>= fun x => (game x).key,
   ext >>= fun x => (game x).relation⟩

/-- The selected bound's three recovery losses independent of the enrollment secret. -/
noncomputable def selectedEnrollmentRecoveryError (limbs cost roles s T U V : Nat) : ℝ≥0∞ :=
  s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) +
    (deviceTrialLoss limbs T U roles (cost+cost) +
      V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹)))

/-- The selected bound's table and BBS losses independent of the enrollment secret. -/
noncomputable def selectedEnrollmentPublicError (limbs reps bits cost roles ht hx T U hb V : Nat) : ℝ :=
  (min 1 (scarcityAllowance limbs reps bits (cost+cost) roles ht hx +
    trialAllowance limbs reps roles ht hx T U)).toReal + (bbsAllowance (cost+cost) hb V).toReal

variable (original : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
variable (verifier : Nonce → PreNonceVerifier G1 Tom (Out × (Fin 2 → Nat)) limbs coreCount L cfg I pg)

/-- Authentication of the actual read-only verifier at a uniformly sampled nonzero
P-256 enrollment. One finite footprint suffices for all sampled keys, and every
trial runs the same public pre-issuance and realized wallet continuation. -/
theorem random_enrolled_read_authentication [DecidableEq G1] [DecidableEq Tom]
    (payload : Fin 2 → ByteArray) (originalParsed : ∀ n, ParsedBindingTail pg (original n))
    (selected : I.K → Nonce → InnerDigestNative.Observation Out limbs cfg.reps × SigningLog → Bool)
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (indexFits : limbs*cfg.reps ≤ 65536) (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (read : I.PK → Nonce → Out → OracleComp VerifierReads (Option ByteArray))
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (outsideShake : ByteArray → Prefix128) (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (qH qG s : Nat)
    (signBudget : ∀ (d : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (d.val • p256Generator)) (fun t => physicalSignCost t = true) s)
    (shaBudget : ∀ (d : EnrollmentSecret) st n, PFunctor.FreeM.IsChargeBound (wallet st n (d.val • p256Generator)) clientShaCharge qH)
    (shakeBudget : ∀ (d : EnrollmentSecret) st n, IsQueryBoundP (wallet st n (d.val • p256Generator)) asksShake qG)
    (ht hx T U hb V : Nat) (sg : SigGens G1 L) (hsg : ∀ n, (verifier n).core.sg = sg)
    (domOK : ∀ n o, let v := verifier n
      v.ok o = true → v.core.domain ((v.scalar 0).statement o) = I.dom (v.core.pk ((v.scalar 0).statement o)))
    (coreDecoded : ∀ n o, let v := verifier n
      v.ok o = true → v.core.commitments ((v.scalar 0).statement o) =
        List.ofFn (DeviceCanonicalCodecs.Stmt.decoded v.codec (v.device.statement o)).coreCommitments)
    (positions : ∀ k n o, let v := verifier n
      v.ok o = true → v.core.pk ((v.scalar 0).statement o) = I.pk k →
      ∃ len : (v.core.committedIndexes ((v.scalar 0).statement o)).length = coreCount,
        ∀ j, (v.core.committedIndexes ((v.scalar 0).statement o))[(v.codec.request.corePosition j).val]'
          (by simpa only [len] using (v.codec.request.corePosition j).isLt) = signedIndex j)
    (framed : ∀ k n (o : InnerDigestNative.Observation (Out × (Fin 2 → Nat)) limbs cfg.reps × SigningLog),
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n) o = true →
      ∃ s m hn, innerMessage pg (verifier n) o.1.output = deviceMessageAddress s m hn ∧ 16 ≤ m.size ∧ 32 ≤ hn.size)
    (point : ∀ k n table sh o l,
      registeredScore (profile := profile) pg (verifier n) GT HT valid k schemaWidth (encodeNonce n)
        (fixedObservation (profile := profile) pg (verifier n) table sh (parsed n) (o,padAnswer table payload),l) =
      selected k n (fixedObservation (profile := profile) pg (original n) table sh (originalParsed n) o,l))
    (hincl : ∀ k n table sh o l m, evalVerifierReads table sh (read (I.pk k) n o) = some m →
      Signing.MessageFresh l m →
      selected k n (fixedObservation (profile := profile) pg (original n) table sh (originalParsed n) o,l) = true) :
    let P := fun st n Q => padWallet payload (wallet st n Q)
    let cost := qH + 6 + registeredVerifierShaCharge profile limbs cfg.reps
    let roles := Fintype.card (PARoles profile)
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
    let draw := Signing.sampleSigningKey P256Scalar
    let g := EnrollmentTrials.average draw (fun d => selectedEnrollmentTrials (profile := profile) pg verifier parsed
      encodeNonce GT HT valid schemaWidth keys d.val outsideShake (signingKeyEnrollment cfg.bx width d)
      signedIndex pre P fallback T U V sg)
    let actual := randomEnrolledReadProgram read width outsideShake signedIndex pre wallet
    let p := (adv (Prod.fst <$> runPublic actual (fun _ => none))).toReal
    let err := selectedEnrollmentRecoveryError limbs cost roles s T U V
    let publicErr := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
    p^2 ≤ ((qG+1 : Nat) : ℝ) * ((min 1 (g.recovery err)).toReal + g.issuer + publicErr + p / (2^128 : Nat)) := by
  intro P cost roles
  let draw := Signing.sampleSigningKey P256Scalar
  let accept := fun d : EnrollmentSecret => Prod.fst <$> runPublic
    (enrolledReadVerifier I read d.val outsideShake signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs
      pre wallet []) (fun _ => none)
  let games := fun keys d => selectedEnrollmentTrials (profile := profile) pg verifier parsed
    encodeNonce GT HT valid schemaWidth keys d.val outsideShake (signingKeyEnrollment cfg.bx width d)
    signedIndex pre P fallback T U V sg
  let err := selectedEnrollmentRecoveryError limbs cost roles s T U V
  let publicErr := selectedEnrollmentPublicError limbs cfg.reps cfg.bc cost roles ht hx T U hb V
  let fixed := fun d : EnrollmentSecret => fun keys =>
    (adv (accept d)).toReal ^ 2 ≤ ((qG+1 : Nat) : ℝ) *
      ((min 1 ((games keys d).recovery err)).toReal + (games keys d).issuer + publicErr +
        (adv (accept d)).toReal / (2^128 : Nat))
  have all : ∀ d, ∃ footprint : Finset ByteArray, ∀ keys, footprint ⊆ keys → fixed d keys := by
    intro d
    let enrollment := signingKeyEnrollment cfg.bx width d
    obtain ⟨footprint,bound⟩ := selected_enrolled_authentication (profile := profile) pg original verifier payload
      originalParsed selected parsed encodeNonce indexFits GT HT valid schemaWidth d.val d.property outsideShake
      enrollment signedIndex pre wallet fallback qH qG s (signBudget d) (shaBudget d) (shakeBudget d) ht hx T U hb V sg
      hsg domOK coreDecoded positions framed point
    refine ⟨footprint, fun keys incl => ?_⟩
    have included := enrolledReadVerifier_le_selected (profile := profile) pg original originalParsed read selected
      d.val outsideShake signedIndex enrollment.issuedLimbs pre wallet [] hincl
    have rate := ENNReal.toReal_mono (prEvent_ne_top _) included
    have step := authentication_bound_of_event_le ENNReal.toReal_nonneg rate
      (by positivity : 0 ≤ ((qG+1 : Nat) : ℝ)) (by positivity) (bound keys incl)
    let g := games keys d
    let signError : ℝ≥0∞ := s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞))
    let deviceError : ℝ≥0∞ := deviceTrialLoss limbs T U roles (cost+cost) +
      V * ((((4*cost+3) * ((4*cost+3)-1) / 2 : Nat) : ℝ≥0∞) * (2 * (2^256 : ℝ≥0∞)⁻¹))
    have expanded : (adv (accept d)).toReal ^ 2 ≤ ((qG+1 : Nat) : ℝ) *
        ((min 1 ((adv g.strong + signError) + (adv g.tomRelation + adv g.deviceRelation) + deviceError)).toReal +
          (adv g.issuerForge).toReal + (adv g.issuerKey).toReal + (adv g.bbsRelation).toReal +
          publicErr + (adv (accept d)).toReal / (2^128 : Nat)) := step
    have regroup (a b c x y : ℝ≥0∞) : (a + x) + (b + c) + y = a + b + c + (x + y) := by ac_rfl
    have regroupRates (a b c e : ℝ) : ((a + b) + c) + e = a + (b + c + e) := by ac_rfl
    rw [regroup, regroupRates _ (adv g.issuerForge).toReal (adv g.issuerKey).toReal (adv g.bbsRelation).toReal] at expanded
    exact expanded
  classical
  obtain ⟨footprint, covers⟩ := commonEnrollmentFootprint fixed all
  refine ⟨footprint, fun keys incl => ?_⟩
  intro draw' trials actual p err' publicErr'
  dsimp only [p, actual]
  rw [randomEnrolledReadProgram_eq]
  exact averageEnrollmentQuadratic draw accept (games keys) ((qG+1 : Nat) : ℝ) (2^128 : Nat)
    publicErr err (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le qG)) (by positivity)
    (by unfold publicErr selectedEnrollmentPublicError; positivity) (fun d _ => covers keys incl d)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
