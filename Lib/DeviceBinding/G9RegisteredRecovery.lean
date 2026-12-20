-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9RecoveryProbability
import DeviceBinding.G9RecoveryDevice

/-! # Registered recovery for the original four-entry verifier

The acceptance experiment executes the original verifier on the original phase-2 output.
The recovery experiment retains the original output, the selected sibling proofs and
its actual run count, with one pre-nonce issuance log shared by all runs.
-/

open OracleComp OracleSpec ENNReal

namespace DeviceBinding.CanonicalFourSlot

open Star Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {Out G1 Tom Nonce : Type} {L limbs coreCount : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable (codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount)
variable (scalar : Fin 3 → ScalarVerifierPort Out) (device : CanonicalDevicePort codec Out)
variable (order : ∀ Q : P256Point, p256Order • Q = 0) (messageHash : ByteArray → P256Scalar)
variable (pg : PedGens G1) (GT HT : Tom) (ok : Out → Bool)
variable {I : Issuer BLSScalar G1 L}
variable (core : ScalarCorePort (scalar 0) I pg) (plugins : (i : Fin 2) → ScalarPluginPort (scalar i.succ) pg)
variable [SampleableType Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)
variable (slotNonce : (i : Fin 4) → Stmt codec scalar i → Option ByteArray)

local notation "Answer" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "S" => setting (profile := profile) codec scalar device order messageHash pg GT HT ok
local notation "X" => socket (profile := profile) codec scalar device order messageHash pg GT HT ok core plugins

open Classical in
/-- The original verifier reads its four oracle challenges and checks the issuing key and all
four nonce fields. Presentations satisfying a successful issuance are included in acceptance. -/
noncomputable def fourSlotOriginalRawAcceptExp
    (A : UnfAdv Key Answer BLSScalar G1 RawIssuerMessage Nonce Out I.PK L) : ProbComp Bool := do
  let k ← I.keyGen
  let (st, cache, _) ← (simulateQ (phase1Impl (gameIssue policy.encode policy.admits k))
    (A.phase1 (I.pk k))).run ((fun _ => none), [])
  let nonce ← $ᵗ Nonce
  let (o, afterWallet) ← (simulateQ roImpl (A.phase2 st nonce)).run cache
  let (answers, _) ← (simulateQ roImpl (collectMixed (fun i => keys codec scalar device i o))).run afterWallet
  let accepts := nativeAccepts (profile := profile) codec scalar device order messageHash pg GT HT ok
    (fun _ => True) o (fun i => mixedReply (keys codec scalar device i o) (answers i))
  pure (decide (accepts = true ∧ (X).pkOf ((S).stmt 0 (o, answers)) = I.pk k ∧
    (∀ i, directNonce encodeNonce slotNonce i ((S).stmt i (o, answers)) nonce)))

private theorem simulate_collectMixed {E : Type} [SampleableType E] {n : Nat} (key : Fin n → Key) :
    simulateQ roImpl (collectMixed (Device := E) key) = seqFin (fun i => roStep (key i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [collectMixed, seqFin, askMixed, simulateQ_bind, simulateQ_spec_query, roImpl,
      simulateQ_pure] at ih ⊢
    apply bind_congr
    intro answer
    rw [← ih]

/-- The socket's second pass over the verifier addresses uses the answers from the original
verifier's first pass in the shared lazy random-oracle cache. -/
theorem fourSlotOriginalRawAcceptExp_eq
    (A : UnfAdv Key Answer BLSScalar G1 RawIssuerMessage Nonce Out I.PK L) :
    fourSlotOriginalRawAcceptExp codec scalar device order messageHash pg GT HT ok core plugins
      policy encodeNonce slotNonce A =
    nonceQualifiedAcceptExp X policy.encode policy.admits (directNonce encodeNonce slotNonce)
      (decorateOriginalUnforgeAdv (keys codec scalar device) A) := by
  classical
  simp only [fourSlotOriginalRawAcceptExp, nonceQualifiedAcceptExp, decorateOriginalUnforgeAdv,
    simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure]
  apply bind_congr
  intro k
  apply bind_congr
  rintro ⟨st, cache, log⟩
  apply bind_congr
  intro nonce
  simp only [bind_assoc, pure_bind]
  apply bind_congr
  rintro ⟨o, afterWallet⟩
  apply OracleComp.bind_congr_of_forall_mem_support _
  rintro ⟨answers, afterVerifier⟩ inSupport
  have cached := (collectMixed_run_support (fun i => keys codec scalar device i o) afterWallet inSupport).1
  have reread : (seqFin (fun i => roStep ((S).hashOf i (o, answers)))).run afterVerifier =
      pure (answers, afterVerifier) := by
    rw [← simulate_collectMixed]
    exact collectMixed_run_cached _ _ _ (fun i => by rw [setting_hashOf]; exact cached i)
  simp only [reread, pure_bind, setting_accepts, nativeAccepts, decide_true, Bool.and_true]

end DeviceBinding.CanonicalFourSlot

namespace DeviceBinding.AcceptedTranscript.G9

open Star Socket CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000

variable {limbs coreCount L k : Nat} (base : BbsEphRequest limbs coreCount L)
variable (date : DateRangePortConfig coreCount) (pm : PolynomialPseudonymPortConfig coreCount k)
variable (digest : ByteArray → BindingDigest)
local notation "Output" => RegisteredWireOutput base date pm digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable {profile : Profile} (messageHash : ByteArray → P256Scalar)
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey (base.issuerSetup bp2)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp2 = 0 → x = 0)
variable {Nonce : Type} [SampleableType Nonce] [Fintype Nonce]
variable (policy : RegisteredIssuerPolicy L) (encodeNonce : Nonce → ByteArray)

local notation "R" => originalScalarReads base date pm digest
local notation "V" => registeredScalarPorts base pairing bp2 O W date pm R
local notation "D" => runtimeDevicePort base O
local notation "C" => runtimeBbsCorePort base pairing bp2 O W keyGen key sign issuer point nondegenerate
local notation "P" => registeredPlugins base pairing bp2 O W date pm R
local notation "Answer" => MixedChallenge profile limbs base.transfer.reps base.transfer.bc
local notation "Decorated" => Output × (Fin 4 → Answer)
local notation "S" => setting (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true)
local notation "X" => socket (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
  base.pedersen tomGT tomHT (fun _ => true) C P
local notation "I" => BbsIssuerSetup.issuerModel (base.issuerSetup bp2) keyGen key sign
local notation "SlotNonce" => registeredSlotNonce base pairing bp2 O W date pm R
local notation "Binds" => directNonce encodeNonce SlotNonce
local notation "Disclosed" => runtimeRawDisclosed base O policy
local notation "Adv" => UnfAdv Key Answer BLSScalar BlsG1 RawIssuerMessage Nonce Output
  (ConfiguredBbsPublicKey (base.issuerSetup bp2)) L
local notation "Decorate" => decorateOriginalUnforgeAdv (keys (deviceCodec base) V D)
local notation "Siblings" => (fun i : Fin 4 => Proof (profile := profile) (deviceCodec base) V i)
local notation "Recovered" => K × List (Fin L → RawIssuerMessage) × Nonce × ExtOut Decorated Siblings
local notation "DeviceLimbs" => (fun M : Fin L → RawIssuerMessage =>
  List.ofFn (fun j => ZMod.val (policy.encode (M (base.layout.layout.limbsSignedIndex j)))))

/-- The chosen siblings return one checked raw issuance and the actual device signature.
The public key uses that issuance's signed limbs, and the verification point is the original
entry's presented ECDSA point. The message is the exact retained original statement. -/
def RealLayoutRecoveryEvent (z : Recovered) : Prop :=
  let _ := p256ScalarModule p256_order_annihilates
  ∃ o π₂ M ops sig Q, z.2.2.2 = some (o, π₂) ∧
    (S).ok o = true ∧ (X).pkOf ((S).stmt 0 o) = (I).pk z.1 ∧
    (∀ i, Binds i ((S).stmt i o) z.2.2.1) ∧ CompatPairs S (X).slot o π₂ ∧
    RecoveryChecked X policy.encode policy.admits (Disclosed ∘ Prod.fst) z.1 z.2.1 o π₂ ∧
    recoveryRecord X policy.encode z.2.1 o π₂ = some M ∧
    selectedDeviceResult D V p256_order_annihilates messageHash base.pedersen tomGT tomHT
      (fun _ => true) C P o π₂ = .inl (ops, sig) ∧
    Q ≠ 0 ∧ p256CanonicalCoordinates Q = some (keyXY base.transfer.bx (DeviceLimbs M)) ∧
    SignatureValid p256XModOrder p256Generator Q
      (messageHash o.1.output.retained.retained.2.statement.val) sig.1 sig.2 ∧
    Signing.verificationPoint p256Generator Q (messageHash o.1.output.retained.retained.2.statement.val) sig =
      (signingTarget D o.1).presentedK

omit [SampleableType Nonce] [Fintype Nonce] in
private theorem realLayoutRecoveryEvent_of_checked
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (z : Recovered)
    (h : RecoveryEvent X policy.encode policy.admits Binds (Disclosed ∘ Prod.fst) z) :
    RealLayoutRecoveryEvent base date pm digest pairing bp2 messageHash keyGen key sign issuer point
      nondegenerate policy encodeNonce z := by
  obtain ⟨o, π₂, hout, hok, hpk, hnonce, hpairs, hchecked⟩ := h
  have checked := hchecked
  obtain ⟨M, _, _, _, hrecord, _, hadmits, _, _, _, _, _, hplugins⟩ := checked
  obtain ⟨ops, sig, hext, _, hwire, _⟩ := hplugins 2
  have hresult : selectedDeviceResult D V p256_order_annihilates messageHash base.pedersen tomGT tomHT
      (fun _ => true) C P o π₂ = .inl (ops, sig) := hext
  obtain ⟨Q, hQ, hcoordinates, hvalid, hpoint⟩ := realLayoutRecoveredDevice base date pm digest pairing bp2
    messageHash keyGen key sign issuer point nondegenerate policy o π₂ M ops sig hpairs hresult hwire
      (deviceChecks M hadmits)
  exact ⟨o, π₂, M, ops, sig, Q, hout, hok, hpk, hnonce, hpairs, hchecked, hrecord, hresult, hQ, hcoordinates, hvalid, hpoint⟩

/-- The recovery runs phase 1 once and returns the original tuple, selected siblings, and the
actual number of complete phase-2 runs. -/
noncomputable def realLayoutRecoveryExperiment (A : Adv) (q₂ : Nat) : ProbComp (Recovered × Nat) :=
  fullRecoveryExtract X policy.encode policy.admits (Decorate A) (q₂ + 4)

/-- The original registered verifier's acceptance is bounded by the probability of joint
checked recovery plus the existing native ROM reduction bound. The same extractor uses at
most `1 + (q₂ + 8) * fourEll` expected complete phase-2 runs. -/
theorem realLayoutRecovery
    (injectiveNonce : Function.Injective encodeNonce)
    (checkedMap : base.disclosures = policy.readDisclosed)
    (seedChecks : ∀ M, policy.admits M → ∀ i,
      policy.encode (M (base.layout.layout.indexes (pm.positions i))) ≠ 0)
    (deviceChecks : ∀ M, policy.admits M → IsDeviceEncoding base.transfer.bx (DeviceLimbs M))
    (A : Adv) (q₁ q₂ : Nat)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    adv (fourSlotOriginalRawAcceptExp (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
      tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce A) ≤
      fourSlotRawUnforgeBound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen
        tomGT tomHT (fun _ => true) C P policy Disclosed (Decorate A) q₁ (q₂ + 4) +
      Pr{let z ← (realLayoutRecoveryExperiment base date pm digest pairing bp2 messageHash keyGen key sign issuer point
        nondegenerate policy A q₂)}[RealLayoutRecoveryEvent base date pm digest pairing bp2 messageHash
          keyGen key sign issuer point nondegenerate policy encodeNonce z.1] ∧
    expRuns (realLayoutRecoveryExperiment base date pm digest pairing bp2 messageHash keyGen key sign issuer point
      nondegenerate policy A q₂) ≤ 1 + ((q₂ + 8) * fourEll profile limbs base.transfer.reps base.transfer.bc : ℝ≥0∞) := by
  have hWired := registeredSocket_wired base pairing bp2 O W date pm R messageHash (fun _ => true)
    keyGen key sign issuer point nondegenerate (profile := profile)
  have hDomain : DomOK X := fun z _ => runtimeBbsCore_domain base pairing bp2 O W keyGen key sign
    issuer point nondegenerate z.1
  have hDisclosed : DisclosedOK X policy.encode (Disclosed ∘ Prod.fst) := fun z _ =>
    runtimeBbsCore_disclosed base pairing bp2 O W policy keyGen key sign issuer point nondegenerate checkedMap z.1
  have hIssued : IssLink X policy.encode policy.admits := by
    refine g9RegisteredIssLink (deviceCodec base) V D messageHash base.pedersen tomGT tomHT (fun _ => true)
      C P policy.encode policy.admits base.layout.layout.indexes date.position pm.positions
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ hLength => hLength)
      (fun _ _ hLength hValues => ⟨hLength, hValues⟩) seedChecks ?_
    intro M admitted
    have selected := deviceChecks M admitted
    change IsDeviceEncoding base.transfer.bx
      (List.ofFn fun j => (policy.encode (M (base.layout.layout.indexes (base.layout.layout.position j)))).val)
    simpa only [base.layout.layout.atPosition] using selected
  have hd := unforge_hashMult (profile := profile) (deviceCodec base) V D p256_order_annihilates messageHash
    base.pedersen tomGT tomHT (fun _ => true)
  have hslots := fourSlotBounds profile limbs base.transfer.reps base.transfer.bc
  have hphase₂ := decorateOriginalUnforgeAdv_queryBound (keys (deviceCodec base) V D) A q₂ hq₂
  constructor
  · have transport := fourSlotOriginalRawAcceptExp_eq (profile := profile) (deviceCodec base) V D
      p256_order_annihilates messageHash base.pedersen tomGT tomHT (fun _ => true) C P policy encodeNonce SlotNonce A
    refine (le_of_eq (congrArg adv transport)).trans ?_
    have hb := recover X policy.encode policy.admits Binds (fun _ => 1) (Disclosed ∘ Prod.fst) 1
      (fourEll profile limbs base.transfer.reps base.transfer.bc) hd hslots
      (socket_coreSound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen tomGT tomHT
        (fun _ => true) C P)
      (socket_plugSound (deviceCodec base) V D p256_order_annihilates messageHash base.pedersen tomGT tomHT
        (fun _ => true) C P) hWired hDisclosed hDomain hIssued
      (directNonce_bound encodeNonce injectiveNonce SlotNonce) (Decorate A) q₁ (q₂ + 4)
      (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
      (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hphase₂ st n))
    have hmono := prEvent_mono
      (realLayoutRecoveryExperiment base date pm digest pairing bp2 messageHash keyGen key sign issuer point
        nondegenerate policy A q₂)
      (fun z => RecoveryEvent X policy.encode policy.admits Binds (Disclosed ∘ Prod.fst) z.1)
      (fun z => RealLayoutRecoveryEvent base date pm digest pairing bp2 messageHash keyGen key sign issuer point
        nondegenerate policy encodeNonce z.1)
      (fun z hz => realLayoutRecoveryEvent_of_checked base date pm digest pairing bp2 messageHash keyGen key sign
        issuer point nondegenerate policy encodeNonce deviceChecks z.1 hz)
    refine le_trans ?_ (add_le_add_right hmono _)
    simpa only [fourSlotRawUnforgeBound, realLayoutRecoveryExperiment, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul, mul_one,
      show (3 + 1 : Nat) = 4 from rfl, Nat.cast_ofNat, show (3 + 1 : ℝ≥0∞) = 4 by norm_num] using! hb
  · have hc := fullRecoveryExtract_cost X policy.encode policy.admits hd hslots (Decorate A) (q₂ + 4)
      (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hphase₂ st n))
    simpa only [realLayoutRecoveryExperiment, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, one_mul,
      show (3 + 1 : Nat) = 4 from rfl, show (3 + 1 : ℝ≥0∞) = 4 by norm_num,
      add_assoc, show (4 + 4 : ℝ≥0∞) = 8 by norm_num] using! hc

end DeviceBinding.AcceptedTranscript.G9
