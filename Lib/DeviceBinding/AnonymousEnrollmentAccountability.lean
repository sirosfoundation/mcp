-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentGame

/-! # Recovery accountability for a retained anonymous presentation

The approved target scores the output of a coupled extraction experiment on
the retained original. The original-run event is verifier acceptance.
An existential opening of a hiding commitment cannot independently identify
the original credential. The definitions below use openings actually returned
by the recovery algorithm. The reduction must still produce those outputs
from the actual compatible replays, with explicit loss terms.
-/

namespace DeviceBinding.AnonymousEnrollment
open Socket

private local instance : Module P256Scalar P256Point :=
  p256ScalarModule p256_order_annihilates

variable {honest controlled L width limbs : Nat} {G1 PK Nonce : Type}
variable [AddCommGroup G1] [Module BLSScalar G1]
variable {schema : Schema L width limbs}

/-- Values to be supplied by the actual compatible-pair recovery. The full
vector comes from the BBS core and the openings are its ordered device slice.
The signature is the extracted P-256 signature for the retained target. -/
structure Recovery (L limbs : Nat) where
  messages : Fin L → BLSScalar
  openings : Fin limbs → BLSScalar × BLSScalar
  signature : Signing.Signature P256Scalar

/-- Check the signature at the exact message's retained SHA-256 digest and
at the exact point K announced in the original presentation. -/
def RetainedAcceptance.SignatureFits (accepted : RetainedAcceptance G1 L limbs) (Q : P256Point)
    (signature : Signing.Signature P256Scalar) : Prop :=
  let h := InnerDigestSigning.p256Representative accepted.digest
  Signing.verificationPoint p256Generator Q h signature = accepted.view.target.presentedK ∧
    SignatureValid p256XModOrder p256Generator Q h signature.1 signature.2

omit [AddCommGroup G1] [Module BLSScalar G1] in
/-- At fixed message digest, exact K and nonzero signature scalars, the
signature's validating device point is unique. -/
theorem RetainedAcceptance.SignatureFits.key_eq {accepted : RetainedAcceptance G1 L limbs}
    {Q Q' : P256Point} {signature : Signing.Signature P256Scalar}
    (a : accepted.SignatureFits Q signature) (b : accepted.SignatureFits Q' signature) : Q = Q' := by
  have scaled : (signature.1 / signature.2) • Q = (signature.1 / signature.2) • Q' :=
    add_left_cancel (a.1.trans b.1.symm)
  have nonzero : signature.1 / signature.2 ≠ 0 := div_ne_zero a.2.1 a.2.2.1
  have zero : (signature.1 / signature.2) • (Q - Q') = 0 := by
    rw [smul_sub, sub_eq_zero]
    exact scaled
  exact sub_eq_zero.mp ((smul_eq_zero.mp zero).resolve_left nonzero)

/-- A concrete recovered opening of the original designated commitment at
each ordered EV-3 index, using the recovered full BBS vector. -/
def Recovery.OpensOriginal (pg : PedGens G1) (accepted : RetainedAcceptance G1 L limbs)
    (witness : Recovery L limbs) : Prop :=
  ∀ j, Opens pg (accepted.view.commitments j) (witness.openings j) ∧
    (witness.openings j).1 = witness.messages (accepted.view.signedIndex j)

/-- An explanation identifies a successful row in the one issuer log. It
binds the recovered vector to the original commitments and the signature to
that row's registered P-256 point and the original message and K. -/
structure Explains (pg : PedGens G1) (original : Original schema PK Nonce G1 honest controlled)
    (accepted : RetainedAcceptance G1 L limbs) (witness : Recovery L limbs)
    (entry : Issuance original.registry schema) : Prop where
  retained : original.accepted = some accepted
  domain : accepted.view.domain = original.issuerDomain
  signedIndexes : accepted.view.signedIndex = schema.deviceIndex
  issued : entry ∈ original.issued
  issuedDomain : entry.record.domain = accepted.view.domain
  fullVector : entry.record.messages = witness.messages
  opens : witness.OpensOriginal pg accepted
  signature : accepted.SignatureFits entry.record.publicKey witness.signature

/-- Scan the supplied opening vectors in EV-3 order, returning the first
position with different BLS message coefficients. -/
def Recovery.firstConflictingPosition (a b : Recovery L limbs) : Option (Fin limbs) :=
  (List.finRange limbs).find? fun j => decide ((a.openings j).1 ≠ (b.openings j).1)

/-- A computed position and its readback proofs. Both concrete openings use
the same generators and open the same commitment in the retained original.
Both message coefficients come from the same signed position. -/
structure CompetingOpeningCertificate (pg : PedGens G1)
    (original : Original schema PK Nonce G1 honest controlled)
    (accepted : RetainedAcceptance G1 L limbs) (a b : Recovery L limbs) where
  position : Fin limbs
  selected : a.firstConflictingPosition b = some position
  retained : original.accepted = some accepted
  signedIndexes : accepted.view.signedIndex = schema.deviceIndex
  firstOpens : Opens pg (accepted.view.commitments position) (a.openings position)
  secondOpens : Opens pg (accepted.view.commitments position) (b.openings position)
  firstValue : (a.openings position).1 = a.messages (accepted.view.signedIndex position)
  secondValue : (b.openings position).1 = b.messages (accepted.view.signedIndex position)
  coefficientsDiffer : (a.openings position).1 ≠ (b.openings position).1

namespace CompetingOpeningCertificate

variable {pg : PedGens G1} {original : Original schema PK Nonce G1 honest controlled}
variable {accepted : RetainedAcceptance G1 L limbs} {a b : Recovery L limbs}

def commitment (certificate : CompetingOpeningCertificate pg original accepted a b) : G1 :=
  accepted.view.commitments certificate.position

def signedIndex (certificate : CompetingOpeningCertificate pg original accepted a b) : Fin L :=
  accepted.view.signedIndex certificate.position

def firstOpening (certificate : CompetingOpeningCertificate pg original accepted a b) :
    BLSScalar × BLSScalar :=
  a.openings certificate.position

def secondOpening (certificate : CompetingOpeningCertificate pg original accepted a b) :
    BLSScalar × BLSScalar :=
  b.openings certificate.position

theorem signedIndex_schema (certificate : CompetingOpeningCertificate pg original accepted a b) :
    certificate.signedIndex = schema.deviceIndex certificate.position :=
  congrFun certificate.signedIndexes certificate.position

theorem openingEquations (certificate : CompetingOpeningCertificate pg original accepted a b) :
    certificate.commitment = certificate.firstOpening.1 • pg.Y0 + certificate.firstOpening.2 • pg.Y1 ∧
    certificate.commitment = certificate.secondOpening.1 • pg.Y0 + certificate.secondOpening.2 • pg.Y1 :=
  ⟨certificate.firstOpens, certificate.secondOpens⟩

theorem differentMessages (certificate : CompetingOpeningCertificate pg original accepted a b) :
    a.messages certificate.signedIndex ≠ b.messages certificate.signedIndex := by
  intro same
  exact certificate.coefficientsDiffer
    (certificate.firstValue.trans (same.trans certificate.secondValue.symm))

/-- If the retained view is the canonical reader's EV-3 projection of the
original, the certificate refers to the decoded core commitment and actual
BBS signed index at exactly the same core position. The reader supplies the
ordered committed-index vector from that original core. -/
theorem canonicalReadback {Tom Out : Type} {coreCount : Nat} {cfg : TransferConfig}
    {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
    (certificate : CompetingOpeningCertificate pg original accepted a b)
    (device : CanonicalDevicePort codec Out) (out : Out) (committedIndexes : Fin coreCount → Fin L)
    (read : accepted.view =
      canonicalAcceptedView device out original.issuerDomain (committedIndexes ∘ codec.request.corePosition)) :
    let corePosition := codec.request.corePosition certificate.position
    certificate.commitment =
      (DeviceCanonicalCodecs.Stmt.decoded codec (device.statement out)).coreCommitments corePosition ∧
    certificate.signedIndex = committedIndexes corePosition :=
  ⟨congrArg (fun view => view.commitments certificate.position) read,
    congrArg (fun view => view.signedIndex certificate.position) read⟩

/-- Subtract the two original-commitment equations to obtain the Pedersen
relation on the supplied openings. -/
theorem pedersen (certificate : CompetingOpeningCertificate pg original accepted a b) :
    PedRel pg certificate.firstOpening certificate.secondOpening := by
  refine ⟨fun equal => certificate.coefficientsDiffer (congrArg Prod.fst equal), ?_⟩
  have common : certificate.firstOpening.1 • pg.Y0 + certificate.firstOpening.2 • pg.Y1 =
      certificate.secondOpening.1 • pg.Y0 + certificate.secondOpening.2 • pg.Y1 :=
    certificate.openingEquations.1.symm.trans certificate.openingEquations.2
  rw [sub_smul, sub_smul]
  calc
    _ = (certificate.firstOpening.1 • pg.Y0 + certificate.firstOpening.2 • pg.Y1) -
        (certificate.secondOpening.1 • pg.Y0 + certificate.secondOpening.2 • pg.Y1) := by abel
    _ = 0 := sub_eq_zero.mpr common

end CompetingOpeningCertificate

private theorem Explains.key_eq_of_coefficients_eq (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {a b : Recovery L limbs}
    {first second : Issuance original.registry schema}
    (ha : Explains pg original accepted a first) (hb : Explains pg original accepted b second)
    (coefficients : ∀ j, (a.openings j).1 = (b.openings j).1) :
    first.record.publicKey = second.record.publicKey := by
  apply first.publicKey_eq_of_limbs_eq second
  intro j
  rw [ha.fullVector, hb.fullVector, ← ha.signedIndexes]
  exact (ha.opens j).2.symm.trans ((coefficients j).trans (hb.opens j).2)

/-- Different canonical points require different derived coordinate limbs.
Two explanations of the same original therefore give a conflicting pair
by scanning their supplied openings. The proofs of explanation identify
the original view even when each recovery supplies it separately. -/
def Explains.conflictingOpenings (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {firstView secondView : RetainedAcceptance G1 L limbs} {a b : Recovery L limbs}
    {first second : Issuance original.registry schema}
    (ha : Explains pg original firstView a first) (hb : Explains pg original secondView b second)
    (different : first.record.publicKey ≠ second.record.publicKey) :
    CompetingOpeningCertificate pg original firstView a b := by
  have viewEq := Option.some.inj (ha.retained.symm.trans hb.retained)
  subst secondView
  cases selected : a.firstConflictingPosition b with
  | none =>
    exfalso
    apply different
    apply Explains.key_eq_of_coefficients_eq pg ha hb
    intro j
    by_contra mismatch
    exact (List.find?_eq_none.mp selected j (List.mem_finRange j)) (decide_eq_true mismatch)
  | some j =>
    have mismatch := List.find?_some
      (p := fun i : Fin limbs => decide ((a.openings i).1 ≠ (b.openings i).1)) selected
    exact ⟨j, selected, ha.retained, ha.signedIndexes, (ha.opens j).1, (hb.opens j).1,
      (ha.opens j).2, (hb.opens j).2, of_decide_eq_true mismatch⟩

/-- The scan identifies different issued scalars at one common signed index
of the original, even if the successful issuances differ at other positions. -/
theorem Explains.conflictingOpenings_issuedValues (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {firstView secondView : RetainedAcceptance G1 L limbs} {a b : Recovery L limbs}
    {first second : Issuance original.registry schema}
    (ha : Explains pg original firstView a first) (hb : Explains pg original secondView b second)
    (different : first.record.publicKey ≠ second.record.publicKey) :
    let certificate := ha.conflictingOpenings pg hb different
    first.record.messages certificate.signedIndex ≠ second.record.messages certificate.signedIndex := by
  intro certificate
  rw [ha.fullVector, hb.fullVector]
  exact certificate.differentMessages

/-- The selected conflicting scalars are the different canonical coordinate
limbs in the two enrollment records at that position. -/
theorem Explains.conflictingOpenings_issuedLimbs (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {firstView secondView : RetainedAcceptance G1 L limbs} {a b : Recovery L limbs}
    {first second : Issuance original.registry schema}
    (ha : Explains pg original firstView a first) (hb : Explains pg original secondView b second)
    (different : first.record.publicKey ≠ second.record.publicKey) :
    let certificate := ha.conflictingOpenings pg hb different
    (original.registry.enrollment schema first.owner).issuedLimbs[certificate.position.val]? ≠
      (original.registry.enrollment schema second.owner).issuedLimbs[certificate.position.val]? := by
  intro certificate same
  rw [← first.limbs_signed, ← second.limbs_signed] at same
  have values : (first.record.messages (schema.deviceIndex certificate.position)).val =
      (second.record.messages (schema.deviceIndex certificate.position)).val := by
    simpa [List.getElem?_ofFn, certificate.position.isLt] using same
  apply ha.conflictingOpenings_issuedValues pg hb different
  rw [show (ha.conflictingOpenings pg hb different).signedIndex = schema.deviceIndex certificate.position
    from certificate.signedIndex_schema]
  exact ZMod.val_injective _ values

/-- Two concrete recoveries of one original attribute it to the same point
or supply a Pedersen relation at a common original EV-3 commitment. -/
theorem Explains.sameKey_or_pedersenBreak (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {a b : Recovery L limbs}
    {first second : Issuance original.registry schema}
    (ha : Explains pg original accepted a first) (hb : Explains pg original accepted b second) :
    first.record.publicKey = second.record.publicKey ∨
      ∃ j, PedRel pg (a.openings j) (b.openings j) := by
  classical
  by_cases same : first.record.publicKey = second.record.publicKey
  · exact Or.inl same
  · let certificate := ha.conflictingOpenings pg hb same
    exact Or.inr ⟨certificate.position, certificate.pedersen⟩

/-- Recovery accountability is measured on the witness actually returned by
the extractor. A controlled-key explanation is legitimate on its own. -/
def Explained (pg : PedGens G1) (original : Original schema PK Nonce G1 honest controlled)
    (witness : Recovery L limbs) : Prop :=
  ∃ accepted entry, Explains pg original accepted witness entry

/-- The selected extractor returned no valid explanation of an accepting
original. A proof must charge these outcomes to checked break witnesses
or to the explicit failures of the actual replay schedule. -/
def RecoveryMiss (pg : PedGens G1) (original : Original schema PK Nonce G1 honest controlled)
    (result : Option (Recovery L limbs)) : Prop :=
  original.Accepts ∧ ¬ ∃ witness, result = some witness ∧ Explained pg original witness

/-- This coupled recovery event selects the honest key from the explained
issuance row and scores freshness in that key's immutable original history. -/
def RecoveredHonestFresh (pg : PedGens G1) (original : Original schema PK Nonce G1 honest controlled)
    (witness : Recovery L limbs) : Prop :=
  ∃ accepted entry, ∃ who : Fin honest, Explains pg original accepted witness entry ∧
    entry.owner = .inl who ∧ Signing.MessageFresh (original.originalLogs who) accepted.view.target.message

/-- Forgery novelty uses the full per-key challenger log and identifies
signatures up to reflection in s, as in the existing strong signing game. -/
def FullSignatureFresh (original : Original schema PK Nonce G1 honest controlled)
    (replayOnly : Logs honest) (who : Fin honest) (accepted : RetainedAcceptance G1 L limbs)
    (signature : Signing.Signature P256Scalar) : Prop :=
  Signing.Fresh ((LogViews.mk original.originalLogs replayOnly).full who) accepted.view.target.message signature

/-- Replay-only calls at the attributed key are charged separately when their
exact-message signatures hit K or its reflection. -/
def ReplayPointSeen (original : Original schema PK Nonce G1 honest controlled)
    (replayOnly : Logs honest) (who : Fin honest) (accepted : RetainedAcceptance G1 L limbs) : Prop :=
  Signing.PointSeen p256Generator (original.registry.publicKey (.inl who)).val
    (fun _ => InnerDigestSigning.p256Representative accepted.digest) accepted.view.target (replayOnly who)

/-- An unissued vector counts as a BBS forgery only with the actual BBS
signature equation at the retained domain and the real issuer's secret. -/
def UnissuedCoreForgery (sg : SigGens G1 L) (issuerSecret : BLSScalar)
    (original : Original schema PK Nonce G1 honest controlled)
    (accepted : RetainedAcceptance G1 L limbs) (messages : Fin L → BLSScalar) (A : G1) (e : BLSScalar) :
    Prop :=
  original.accepted = some accepted ∧ accepted.view.domain = original.issuerDomain ∧
    SigEq sg accepted.view.domain issuerSecret messages A e ∧
    ¬ ∃ entry ∈ original.issued, entry.record.domain = accepted.view.domain ∧ entry.record.messages = messages

end DeviceBinding.AnonymousEnrollment
