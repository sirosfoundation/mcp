-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousEnrollmentGame

/-! # Recovery accountability for a retained anonymous presentation

Review proposal. The original-run event is acceptance. Recovery accountability
scores the output of a coupled extraction experiment on that same original.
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

/-- Two concrete recoveries of one original cannot assign different device
points without supplying different openings of one original EV-3 commitment.
The two recoveries may return different full BBS vectors and signatures. -/
theorem Explains.sameKey_or_pedersenBreak (pg : PedGens G1)
    {original : Original schema PK Nonce G1 honest controlled}
    {accepted : RetainedAcceptance G1 L limbs} {a b : Recovery L limbs}
    {first second : Issuance original.registry schema}
    (ha : Explains pg original accepted a first) (hb : Explains pg original accepted b second) :
    first.record.publicKey = second.record.publicKey ∨
      ∃ j, PedRel pg (a.openings j) (b.openings j) := by
  classical
  by_cases same : ∀ j, (a.openings j).1 = (b.openings j).1
  · left
    apply first.publicKey_eq_of_limbs_eq second
    intro j
    rw [ha.fullVector, hb.fullVector, ← ha.signedIndexes]
    exact (ha.opens j).2.symm.trans ((same j).trans (hb.opens j).2)
  · right
    push Not at same
    obtain ⟨j, different⟩ := same
    refine ⟨j, fun equal => different (congrArg Prod.fst equal), ?_⟩
    have common := (ha.opens j).1.symm.trans (hb.opens j).1
    rw [sub_smul, sub_smul]
    calc
      _ = ((a.openings j).1 • pg.Y0 + (a.openings j).2 • pg.Y1) -
          ((b.openings j).1 • pg.Y0 + (b.openings j).2 • pg.Y1) := by abel
      _ = 0 := sub_eq_zero.mpr common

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
