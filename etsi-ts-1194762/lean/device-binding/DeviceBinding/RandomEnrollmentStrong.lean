-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.RandomEnrollmentRead

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem runStrongCoins {A : Type} (hash : ByteArray → P256Scalar)
    (secret : P256Scalar) (draw : ProbComp A) (log : SigningLog) :
    (simulateQ (Signing.signingImpl p256XModOrder p256Generator hash secret)
      (liftComp draw (Signing.SigningSpec P256Scalar ByteArray))).run log =
      (fun a => (a, log)) <$> draw := by
  rw [OracleComp.liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.signingImpl p256XModOrder p256Generator hash secret)
    (liftM ((Signing.SigningSpec P256Scalar ByteArray).query (.inl t)) :
      OracleComp (Signing.SigningSpec P256Scalar ByteArray) (unifSpec.Range t))).run st = _
  rw [simulateQ_spec_query]
  exact Signing.signingCoins_run p256XModOrder p256Generator hash secret t st

variable {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

open Classical in
/-- The selected strong adversary at a fixed public world receives only the P-256
public key and signing replies. It plays the issuer locally and passes the real
pre-issuance state and nonce to both wallet passes. -/
noncomputable def selectedEnrollmentStrongAdversary
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample) (Q : P256Point) :
    OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) :=
  if hQ : Q ≠ 0 then do
    let enrollment := canonicalDeviceEnrollment cfg.bx width Q hQ
    let k ← liftComp I.keyGen (Signing.SigningSpec P256Scalar ByteArray)
    let z ← liftComp (preNonceDraw I k Q signedIndex enrollment.issuedLimbs pre)
      (Signing.SigningSpec P256Scalar ByteArray)
    let client := fixedSigningClient (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth
      (encodeNonce z.2) table outsideShake x (parsed z.2) (wallet z.1.1 z.2)
    Signing.lateForgeryReduction client fallback Q
  else pure (fallback, (0, 0))

private theorem strongCoins_budget {A : Type} (draw : ProbComp A) :
    IsQueryBoundP (liftComp draw (Signing.SigningSpec P256Scalar ByteArray)) (fun q => q.isRight = true) 0 := by
  rw [OracleComp.liftComp_eq_liftM]
  exact isQueryBoundP_liftM_isRight draw

/-- The selected strong adversary forwards at most the signing budgets of
one original pass and one replay. Its issuer setup forwards no P-256 calls. -/
theorem selectedEnrollmentStrongAdversary_budget
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample) (Q : P256Point)
    (s : Nat) (budget : ∀ st n, IsQueryBoundP (wallet st n Q) (fun q => physicalSignCost q = true) s) :
    IsQueryBoundP (selectedEnrollmentStrongAdversary (profile := profile) pg verifier parsed encodeNonce
      GT HT valid schemaWidth width signedIndex pre wallet fallback table outsideShake x Q)
      (fun q => q.isRight = true) (s + s) := by
  unfold selectedEnrollmentStrongAdversary
  split
  · rw [show s + s = 0 + (0 + (s + s)) by simp]
    refine isQueryBoundP_bind (strongCoins_budget _) fun k _ => ?_
    refine isQueryBoundP_bind (strongCoins_budget _) fun z _ => ?_
    let v := verifier z.2
    let client := fixedSigningClient (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce z.2)
      table outsideShake x (parsed z.2) (wallet z.1.1 z.2)
    have base : IsQueryBoundP (client.original Q) (fun q => q.isRight = true) s := by
      let pass := tapePass (observePublicPass (profile := profile) pg v (parsed z.2) (wallet z.1.1 z.2 Q))
        (Rewinding.fixedTape.empty, fun _ => none)
      let choose := fun a : (InnerDigestNative.Observation Out limbs cfg.reps × SigningLog) × ReplayMemo =>
        (if registeredScore (profile := profile) pg v GT HT valid k schemaWidth (encodeNonce z.2) a.1 then
          some (signingTarget v.device a.1.1.output) else none, a)
      change IsQueryBoundP (choose <$> fixedClient table (joinedShake outsideShake x.1) pass) _ _
      rw [isQueryBoundP_map_iff]
      exact fixedClient_signBudget _ _ _ _ (observedTapePass_signBudget (profile := profile) pg v
        (parsed z.2) (wallet z.1.1 z.2 Q) s (budget _ _) _)
    have replay := fixedSigningClient_replayBudget (profile := profile) pg v GT HT valid k schemaWidth
      (encodeNonce z.2) table outsideShake x (parsed z.2) (wallet z.1.1 z.2) Q s (budget _ _)
    change IsQueryBoundP (Signing.lateForgeryReduction client fallback Q) _ _
    rw [Signing.lateForgeryReduction, show s + s = s + (s + 0) by simp]
    exact isQueryBoundP_bind base fun original _ =>
      isQueryBoundP_bind (replay original.2) fun _ _ => isQueryBoundP_pure _ _ _
  · simp

/-- Physical signing at a fixed sampled world agrees with the public-key-only adversary. -/
theorem selectedEnrollmentStrongTrial_eq
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (outside : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample)
    (w : World limbs cfg.reps) (d : EnrollmentSecret) :
    Signing.strongForgeTrial p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ sha outside w)
      (selectedEnrollmentStrongAdversary (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
        width signedIndex pre wallet fallback (sha outside w) outsideShake x) d.val =
      I.keyGen >>= fun k =>
        preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs pre >>=
          fun z => strongAtDraw (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth
            (encodeNonce z.2) outside outsideShake (parsed z.2) (wallet z.1.1 z.2) d.val fallback x w := by
  have hn : d.val • p256Generator ≠ 0 := smul_ne_zero d.property p256Generator_ne_zero
  simp only [Signing.strongForgeTrial, selectedEnrollmentStrongAdversary, dite_eq_left hn,
    simulateQ_bind, StateT.run_bind, runStrongCoins, bind_map_left, map_bind, strongAtDraw, signingKeyEnrollment]

/-- Independent replay-world draws for one original and one alternative. -/
noncomputable def sampleStrongWorld (limbs reps : Nat) : ProbComp (SeedTable × Sample × World limbs reps) := do
  let seed ← $ᵗ SeedTable
  let x ← $ᵗ Sample
  let w ← $ᵗ World limbs reps
  pure (seed, x, w)

/-- The selected strong game averages ordinary random-key strong games over
independent public SHA and SHAKE worlds, with one public-key-only adversary. -/
noncomputable def selectedEnrollmentStrongGame
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (keys : Finset ByteArray)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (outsideShake : ByteArray → Prefix128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) : ProbComp Bool := do
  let ext ← $ᵗ (↥keys → BindingDigest)
  let (seed, x, w) ← sampleStrongWorld limbs cfg.reps
  let table := sha (bbsOutside (bbsOutsideBytes ext) seed) w
  Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
    (selectedEnrollmentStrongAdversary (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      width signedIndex pre wallet fallback table outsideShake x)

/-- The strong term in the averaged bound has exactly the law of the ordinary
strong signing challenger under the independently sampled public environment. -/
theorem selectedEnrollmentStrongGame_eq [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (keys : Finset ByteArray)
    (width : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (outsideShake : ByteArray → Prefix128)
    (signedIndex : Fin limbs → Fin L)
    (pre : I.PK → P256Point → OracleComp (unifSpec + SignSpec BLSScalar G1 L) State)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) :
    (EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun d =>
      selectedEnrollmentTrials (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth keys d.val
        outsideShake (signingKeyEnrollment cfg.bx width d) signedIndex pre wallet fallback T U V sg)).strong =ᵈ
      selectedEnrollmentStrongGame (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth keys
        width outsideShake signedIndex pre wallet fallback := by
  let draw := Signing.sampleSigningKey P256Scalar
  let exterior := $ᵗ (↥keys → BindingDigest)
  let coins := sampleStrongWorld limbs cfg.reps
  let setup := fun (d : EnrollmentSecret) (k : I.K) =>
    preNonceDraw I k (d.val • p256Generator) signedIndex (signingKeyEnrollment cfg.bx width d).issuedLimbs pre (Nonce := Nonce)
  let trial := fun (ext : ↥keys → BindingDigest) (d : EnrollmentSecret) (k : I.K)
      (z : (State × List (Fin L → BLSScalar)) × Nonce) (world : SeedTable × Sample × World limbs cfg.reps) =>
    strongAtDraw (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth
      (encodeNonce z.2) (bbsOutside (bbsOutsideBytes ext) world.1) outsideShake (parsed z.2)
      (wallet z.1.1 z.2) d.val fallback world.2.1 world.2.2
  have original : (EnrollmentTrials.average draw (fun d =>
      selectedEnrollmentTrials (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth keys d.val
        outsideShake (signingKeyEnrollment cfg.bx width d) signedIndex pre wallet fallback T U V sg)).strong =
      (draw >>= fun d => exterior >>= fun ext => I.keyGen >>= fun k => setup d k >>= fun z =>
        coins >>= trial ext d k z) := by
    simp only [EnrollmentTrials.average, selectedEnrollmentTrials, publicIssuedState, registeredStrongDraw,
      coins, sampleStrongWorld, bind_assoc, pure_bind, exterior, setup, trial]
  rw [original]
  unfold selectedEnrollmentStrongGame
  refine (OracleComp.EvalDistEq.bind_bind_swap _ _ _).trans ?_
  apply _root_.EvalDistEq.bind_right
  intro ext
  have rearrange : (draw >>= fun d => I.keyGen >>= fun k => setup d k >>= fun z => coins >>= trial ext d k z) =ᵈ
      (draw >>= fun d => coins >>= fun w => I.keyGen >>= fun k => setup d k >>= fun z => trial ext d k z w) := by
    apply _root_.EvalDistEq.bind_right
    intro d
    refine (_root_.EvalDistEq.bind_right _ fun k => OracleComp.EvalDistEq.bind_bind_swap (setup d k) coins _).trans ?_
    exact OracleComp.EvalDistEq.bind_bind_swap I.keyGen coins _
  refine rearrange.trans ((OracleComp.EvalDistEq.bind_bind_swap draw coins _).trans ?_)
  apply _root_.EvalDistEq.bind_right
  intro world
  rcases world with ⟨seed, x, w⟩
  simp only [Signing.strongForgeExperiment_eq]
  apply _root_.EvalDistEq.bind_right
  intro d
  rw [selectedEnrollmentStrongTrial_eq]

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
