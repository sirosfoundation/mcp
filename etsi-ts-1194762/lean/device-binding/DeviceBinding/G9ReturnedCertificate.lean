-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9RegisteredRecovery

/-! # The certificate returned by the registered joint extractor. -/

open OracleComp OracleSpec ENNReal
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

/-- The selected issuance, the BBS signature and openings, and every plugin's
returned openings and witness. The fourth witness is the ECDSA signature. -/
structure IssuanceCertificate (OutputT ReplayT RecordT CoreT WitnessT : Type) where
  original : OutputT
  siblings : ReplayT
  record : RecordT
  bbs : CoreT
  plugins : WitnessT

private abbrev SlotValues {n : Nat} (T : Fin n → Type) := (i : Fin n) → T i

local notation "Payload" => IssuanceCertificate Decorated (SlotValues Siblings)
  (Fin L → RawIssuerMessage) (List (BLSScalar × BLSScalar) × (Fin L → BLSScalar) × BlsG1 × BLSScalar)
  (SlotValues (fun p : Fin 3 => List (BLSScalar × BLSScalar) × Meaning.Wit (PairSocket.meaning X p)))

open Classical in
/-- Read the actual outputs on the returned pair. Missing records, core failures and
plugin break results produce no certificate. All lookups take place after the last replay. -/
noncomputable def readIssuanceCertificate (z : Recovered) : Option Payload := do
  let (o, sib) ← z.2.2.2
  let M ← recoveryRecord X policy.encode z.2.1 o sib
  let .sig opsC m A e := (X).coreRes o (sib 0) | none
  let results := fun p : Fin 3 =>
    ((X).ext p ((S).stmt p.succ o) ((S).proof p.succ o) (sib p.succ)).getLeft?
  if h : ∀ p, (results p).isSome then
    some ⟨o, sib, M, (opsC, m, A, e), fun p => (results p).get (h p)⟩
  else none

local notation "Reader" => readIssuanceCertificate base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy
local notation "Joint" => RealLayoutRecoveryEvent base date pm digest pairing bp2 messageHash
  keyGen key sign issuer point nondegenerate policy encodeNonce

/-- Check the returned data directly against the original issuer log, source
commitments and signed positions. The fourth returned witness must reconstruct the
original point on the retained exact message under this same record's canonical key. -/
def CertificateValid (issuerKey : K) (log : List (Fin L → RawIssuerMessage))
    (nonce : Nonce) (c : Payload) : Prop :=
  let _ := p256ScalarModule p256_order_annihilates
  let o := c.original
  let v := c.record
  let h := messageHash o.1.output.retained.retained.2.statement.val
  let sig : Signing.Signature P256Scalar := (c.plugins 2).2
  (X).pkOf ((S).stmt 0 o) = (I).pk issuerKey ∧
  (∀ i, Binds i ((S).stmt i o) nonce) ∧ CompatPairs S (X).slot o c.siblings ∧
  v ∈ log ∧ policy.admits v ∧ (∀ jv ∈ Disclosed o.1, v jv.1 = jv.2) ∧
  c.bbs.2.1 = (fun i => policy.encode (v i)) ∧
  (X).coreRes o (c.siblings 0) = .sig c.bbs.1 c.bbs.2.1 c.bbs.2.2.1 c.bbs.2.2.2 ∧
  SigEq (X).sg ((I).dom ((I).pk issuerKey)) ((I).sk issuerKey) c.bbs.2.1 c.bbs.2.2.1 c.bbs.2.2.2 ∧
  List.Forall₂ (Opens base.pedersen) ((X).coreC ((S).stmt 0 o)) c.bbs.1 ∧
  c.bbs.1.map Prod.fst = ((X).cidx ((S).stmt 0 o)).map c.bbs.2.1 ∧
  (∀ p, (X).ext p ((S).stmt p.succ o) ((S).proof p.succ o) (c.siblings p.succ) =
      .inl (c.plugins p) ∧
    (c.plugins p).1 = ((X).wire p o).map (fun b => c.bbs.1.getD b (0, 0)) ∧
    (c.plugins p).1.map (fun x => some x.1) = ((X).wire p o).map
      (fun b => (((X).cidx ((S).stmt 0 o))[b]?).map c.bbs.2.1) ∧
    ((X).meaning p).rel ((S).stmt p.succ o) (c.plugins p).1 (c.plugins p).2) ∧
  ∃ Q : P256Point, Q ≠ 0 ∧ p256CanonicalCoordinates Q = some (keyXY base.transfer.bx (DeviceLimbs v)) ∧
    SignatureValid p256XModOrder p256Generator Q h sig.1 sig.2 ∧
    Signing.verificationPoint p256Generator Q h sig = (signingTarget D o.1).presentedK

local notation "Valid" => CertificateValid base date pm digest pairing bp2 messageHash keyGen key sign
  issuer point nondegenerate policy encodeNonce

omit [SampleableType Nonce] [Fintype Nonce] in
theorem certificate_of_joint (z : Recovered) (joint : Joint z) :
    ∃ c, Reader z = some c ∧ z.2.2.2 = some (c.original, c.siblings) ∧
      Valid z.1 z.2.1 z.2.2.1 c := by
  classical
  let _ := p256ScalarModule p256_order_annihilates
  obtain ⟨o, sib, v, deviceOps, sig, Q, ho, _, hpk, hn, hp, hc, hv, hdev,
    hQ, coords, valid, pointEq⟩ := joint
  obtain ⟨M, opsC, A, e, hm, mem, adm, coreEq, bbsValid, disc, opens, indexes, plugs⟩ := hc
  obtain rfl : v = M := Option.some.inj (hv.symm.trans hm)
  let result := fun p : Fin 3 =>
    ((X).ext p ((S).stmt p.succ o) ((S).proof p.succ o) (sib p.succ)).getLeft?
  have hall (p : Fin 3) : (result p).isSome := by
    obtain ⟨ops, w, he, _⟩ := plugs p
    simp [result, he]
  let own := fun p : Fin 3 => (result p).get (hall p)
  have heq (p : Fin 3) (ops : DeviceOpenings) (w : ((X).meaning p).Wit)
      (hx : (X).ext p ((S).stmt p.succ o) ((S).proof p.succ o) (sib p.succ) = .inl (ops,w)) :
      own p = (ops,w) := by
    simp [own, result, hx]
  let c : Payload := ⟨o, sib, v, (opsC, fun i => policy.encode (v i), A, e), own⟩
  refine ⟨c, ?_, ho, hpk, hn, hp, mem, adm, disc, rfl, coreEq, bbsValid, opens, indexes, ?_, ?_⟩
  · simp only [readIssuanceCertificate, ho, bind, Option.bind, hm, coreEq]
    change (if h : ∀ p, (result p).isSome then _ else _) = _
    rw [dite_eq_left hall]
  · intro p
    obtain ⟨ops, w, hx, hw, hs, hr⟩ := plugs p
    change _ = Sum.inl (own p) ∧ _ ∧ _ ∧ _
    simp only [c, heq p ops w hx]
    exact ⟨hx, hw, hs, hr⟩
  · have eq := congrArg Prod.snd (heq 2 deviceOps sig hdev)
    change ∃ _, _ ∧ _ ∧ SignatureValid _ _ _ _ (own 2).2.1 (own 2).2.2 ∧
      Signing.verificationPoint _ _ _ (own 2).2 = _
    rw [eq]
    exact ⟨Q, hQ, coords, valid, pointEq⟩

end DeviceBinding.AcceptedTranscript.G9
