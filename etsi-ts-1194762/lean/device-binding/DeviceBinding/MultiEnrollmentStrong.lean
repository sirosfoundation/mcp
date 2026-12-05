-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MultiEnrollmentAuthentication
import DeviceBinding.RandomEnrollmentStrong
import DeviceBinding.ProvisionedEnrollmentRecovery

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon

open OracleComp OracleSpec SharedShaXmd ShakeFork AuxiliaryXmd AuxiliaryTrials
open CanonicalFourSlot Socket

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

variable {Id : P256Point → Type} {G1 Tom Out State Nonce : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable [SampleableType Nonce]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (verifier : Nonce → PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

open Classical in
/-- This adversary builds the enrollment registry from the P-256 challenge point
    and runs actual multi-enrollment pre-issuance locally. Both wallet passes
    use that state and nonce and forward their device-signing queries to the challenger. -/
noncomputable def multiEnrollmentStrongAdversary
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample) (Q : P256Point) :
    OracleComp (Signing.SigningSpec P256Scalar ByteArray) (ByteArray × Signing.Signature P256Scalar) :=
  if hQ : Q ≠ 0 then do
    let k ← liftComp I.keyGen (Signing.SigningSpec P256Scalar ByteArray)
    let z ← liftComp (MultiEnrollmentPreNonce.preNonceDraw (registry Q hQ) I k (pre Q))
      (Signing.SigningSpec P256Scalar ByteArray)
    let client := fixedSigningClient (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth
      (encodeNonce z.2) table outsideShake x (parsed z.2) (wallet z.1.1 z.2)
    Signing.lateForgeryReduction client fallback Q
  else pure (fallback, (0, 0))

private theorem strongCoins_budget {A : Type} (draw : ProbComp A) :
    IsQueryBoundP (liftComp draw (Signing.SigningSpec P256Scalar ByteArray)) (fun q => q.isRight = true) 0 := by
  rw [OracleComp.liftComp_eq_liftM]
  exact isQueryBoundP_liftM_isRight draw

/-- The multi-enrollment strong adversary forwards at most the signing budgets of
one original pass and one replay. Its issuer setup forwards no P-256 calls. -/
theorem multiEnrollmentStrongAdversary_budget
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (table : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample) (Q : P256Point)
    (s : Nat) (budget : ∀ st n, IsQueryBoundP (wallet st n Q) (fun q => physicalSignCost q = true) s) :
    IsQueryBoundP (multiEnrollmentStrongAdversary (profile := profile) pg verifier parsed encodeNonce
      GT HT valid schemaWidth registry pre wallet fallback table outsideShake x Q)
      (fun q => q.isRight = true) (2 * s) := by
  rw [two_mul]
  unfold multiEnrollmentStrongAdversary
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
theorem multiEnrollmentStrongTrial_eq
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat)
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (outside : ByteArray → BindingDigest) (outsideShake : ByteArray → Prefix128) (x : Sample)
    (w : World limbs cfg.reps) (d : EnrollmentSecret) :
    Signing.strongForgeTrial p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ sha outside w)
      (multiEnrollmentStrongAdversary (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
        registry pre wallet fallback (sha outside w) outsideShake x) d.val =
      I.keyGen >>= fun k =>
        MultiEnrollmentPreNonce.preNonceDraw
          (registry (d.val • p256Generator) (smul_ne_zero d.property p256Generator_ne_zero)) I k
          (pre (d.val • p256Generator)) >>=
          fun z => strongAtDraw (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth
            (encodeNonce z.2) outside outsideShake (parsed z.2) (wallet z.1.1 z.2) d.val fallback x w := by
  have hn : d.val • p256Generator ≠ 0 := smul_ne_zero d.property p256Generator_ne_zero
  simp only [Signing.strongForgeTrial, multiEnrollmentStrongAdversary, dite_eq_left hn,
    simulateQ_bind, StateT.run_bind, signing_coins, bind_map_left, map_bind, strongAtDraw]

/-- Condition the random-key signing challenger on one exterior SHA function.
    The signer and both wallet passes reuse the sampled physical SHA world. -/
noncomputable def multiEnrollmentStrongGameAtExterior
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (outside : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128)
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) : ProbComp Bool := do
  let (seed, x, w) ← sampleStrongWorld limbs cfg.reps
  let table := sha (bbsOutside outside seed) w
  Signing.strongForgeExperiment p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table)
    (multiEnrollmentStrongAdversary (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      registry pre wallet fallback table outsideShake x)

/-- The routed recovery trial at a fixed exterior uses the random-key strong
    challenger with actual typed issuance under that exterior. -/
theorem multiEnrollmentStrongGameAtExterior_eq [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (outside : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128)
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) :
    (Signing.sampleSigningKey P256Scalar >>= fun d : EnrollmentSecret =>
      let Q := d.val • p256Generator
      let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
      (routedRecoveryGamesAtExterior (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
        outside d.val outsideShake (Fin.elim0 : Fin 0 → Fin L) []
        (fun pk _ => Prod.fst <$> MultiEnrollmentPreNonce.route reg (I.dom pk) (pre Q pk reg.publicKey) [])
        wallet fallback T U V).strong) =ᵈ
      multiEnrollmentStrongGameAtExterior (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
        outside outsideShake registry pre wallet fallback := by
  let draw := Signing.sampleSigningKey P256Scalar
  let coins := sampleStrongWorld limbs cfg.reps
  let setup := fun (d : EnrollmentSecret) (k : I.K) =>
    MultiEnrollmentPreNonce.preNonceDraw
      (registry (d.val • p256Generator) (smul_ne_zero d.property p256Generator_ne_zero)) I k
      (pre (d.val • p256Generator)) (Nonce := Nonce)
  let trial := fun (d : EnrollmentSecret) (k : I.K)
      (z : (State × MultiEnrollmentPreNonce.IssueLog
        (registry (d.val • p256Generator) (smul_ne_zero d.property p256Generator_ne_zero))) × Nonce)
      (world : SeedTable × Sample × World limbs cfg.reps) =>
    strongAtDraw (profile := profile) pg (verifier z.2) GT HT valid k schemaWidth
      (encodeNonce z.2) (bbsOutside outside world.1) outsideShake (parsed z.2)
      (wallet z.1.1 z.2) d.val fallback world.2.1 world.2.2
  trans (draw >>= fun d => I.keyGen >>= fun k => setup d k >>= fun z => coins >>= trial d k z)
  · apply (show ∀ {p q : ProbComp Bool}, p = q → p =ᵈ q from fun same => by cases same; rfl)
    simp only [routedRecoveryGamesAtExterior, registeredStrongDraw, coins, sampleStrongWorld, bind_assoc, pure_bind]
    apply bind_congr
    intro d
    apply bind_congr
    intro k
    rw [← MultiEnrollmentPreNonce.preNonceDraw_flatten_eq_standard
      (registry (d.val • p256Generator) (smul_ne_zero d.property p256Generator_ne_zero)) I k
      (d.val • p256Generator) (pre (d.val • p256Generator)), bind_map_left]
  unfold multiEnrollmentStrongGameAtExterior
  have rearrange : (draw >>= fun d => I.keyGen >>= fun k => setup d k >>= fun z => coins >>= trial d k z) =ᵈ
      (draw >>= fun d => coins >>= fun w => I.keyGen >>= fun k => setup d k >>= fun z => trial d k z w) := by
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
  rw [multiEnrollmentStrongTrial_eq]

/-- The multi-enrollment strong game averages ordinary random-key strong games over
independent public SHA and SHAKE worlds, with one public-key-only adversary. -/
noncomputable def multiEnrollmentStrongGame
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (keys : Finset ByteArray)
    (outsideShake : ByteArray → Prefix128)
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray) : ProbComp Bool := do
  let ext ← $ᵗ (↥keys → BindingDigest)
  multiEnrollmentStrongGameAtExterior (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
    (bbsOutsideBytes ext) outsideShake registry pre wallet fallback

/-- The strong term in the averaged bound has exactly the law of the ordinary
strong signing challenger under the independently sampled public environment. -/
theorem multiEnrollmentStrongGame_eq [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (keys : Finset ByteArray)
    (outsideShake : ByteArray → Prefix128)
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) :
    (EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun d =>
      multiEnrollmentTrials (profile := profile) pg verifier
        (registry (d.val • p256Generator) (smul_ne_zero d.property p256Generator_ne_zero))
        parsed encodeNonce GT HT valid schemaWidth keys d.val outsideShake (pre (d.val • p256Generator))
        wallet fallback T U V sg)).strong =ᵈ
      multiEnrollmentStrongGame (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth keys
        outsideShake registry pre wallet fallback := by
  let draw := Signing.sampleSigningKey P256Scalar
  let exterior := $ᵗ (↥keys → BindingDigest)
  let trial := fun (x : ↥keys → BindingDigest) (d : EnrollmentSecret) =>
    let Q := d.val • p256Generator
    let reg := registry Q (smul_ne_zero d.property p256Generator_ne_zero)
    (routedRecoveryGamesAtExterior (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      (bbsOutsideBytes x) d.val outsideShake (Fin.elim0 : Fin 0 → Fin L) []
      (fun pk _ => Prod.fst <$> MultiEnrollmentPreNonce.route reg (I.dom pk) (pre Q pk reg.publicKey) [])
      wallet fallback T U V).strong
  have swap : (draw >>= fun d => exterior >>= fun x => trial x d) =ᵈ
      (exterior >>= fun x => draw >>= trial x) := OracleComp.EvalDistEq.bind_bind_swap _ _ _
  refine EvalDistEq.trans ?_ (_root_.EvalDistEq.bind_right exterior fun x =>
    multiEnrollmentStrongGameAtExterior_eq (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth
      (bbsOutsideBytes x) outsideShake registry pre wallet fallback T U V)
  simpa only [EnrollmentTrials.average, multiEnrollmentTrials, publicIssuedState,
    routedRecoveryGamesAtExterior, trial, exterior, bind_assoc, pure_bind] using swap

/-- The same signing game is retained when the exterior SHAKE function is
    sampled before the target secret. -/
theorem multiEnrollmentStrongGame_average_eq {Exterior : Type} [DecidableEq G1] [DecidableEq Tom]
    (parsed : ∀ n, ParsedBindingTail pg (verifier n)) (encodeNonce : Nonce → ByteArray)
    (GT HT : Tom) (valid : cfg.Valid) (schemaWidth : Nat) (keys : Finset ByteArray)
    (draw : ProbComp Exterior) (outsideShake : Exterior → ByteArray → Prefix128)
    (registry : ∀ Q, Q ≠ 0 → PresentationEnrollmentRegistry (Id Q) L cfg.bx limbs)
    (pre : ∀ Q, MultiEnrollmentPreNonce.Pre (Id := Id Q) (G1 := G1) (L := L) (State := State) I.PK)
    (wallet : State → Nonce → P256Point → OracleComp Client Out) (fallback : ByteArray)
    (T U V : Nat) (sg : SigGens G1 L) :
    (EnrollmentTrials.average draw (fun e => EnrollmentTrials.average (Signing.sampleSigningKey P256Scalar) (fun d =>
      multiEnrollmentTrials (profile := profile) pg verifier
        (registry (d.val • p256Generator) (smul_ne_zero d.property p256Generator_ne_zero))
        parsed encodeNonce GT HT valid schemaWidth keys d.val (outsideShake e) (pre (d.val • p256Generator))
        wallet fallback T U V sg))).strong =ᵈ
      draw >>= fun e => multiEnrollmentStrongGame (profile := profile) pg verifier parsed encodeNonce GT HT valid
        schemaWidth keys (outsideShake e) registry pre wallet fallback :=
  _root_.EvalDistEq.bind_right draw fun e =>
    multiEnrollmentStrongGame_eq (profile := profile) pg verifier parsed encodeNonce GT HT valid schemaWidth keys
      (outsideShake e) registry pre wallet fallback T U V sg

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
