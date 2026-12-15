-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G1SampleBoundary

/-! # Public data and quantifiers for the pairing-sample transformations

The candidate and supplier each take one public registration. Both
transformations are defined before choosing the secret key, the witness
and the errors. Eligibility and reliability enter only their bounds.
Programs are semantic distributions. There is no complexity model. -/

namespace DeviceBinding.AcceptedTranscript.G1.Adaptive

open G9 CanonicalFourSlot G2 Socket OracleComp OracleSpec ENNReal

structure Published where
  L : ℕ
  N : ℕ
  U : ℕ
  k : ℕ
  limbs : ℕ
  base : BbsEphRequest limbs N L
  date : DateRangePortConfig N
  pm : PolynomialPseudonymPortConfig N k
  ctx : RegisteredFrameContext base date pm
  pub : PublicParameters ctx U

namespace Published

abbrev Observation (p : Published) := WireObservation p.limbs p.base.transfer
abbrev Candidate := (p : Published) → ProbComp p.Observation
abbrev Supplier := Published → PairSource

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

noncomputable def project (V : Candidate) : Supplier :=
  fun p => proposedPoints p.pub <$> V p

noncomputable def generate (A : Supplier) : Candidate :=
  fun p => usingSource p.pub pairing (A p)

noncomputable def failure (A : Supplier) (p : Published) :=
  pairMiss p.pub pairing (A p)

noncomputable def error (V : Candidate) (p : Published) (w : PrivateCredential p.L) :=
  viewDistance (p.pub.wallet w) (V p)

noncomputable def honestFailure (p : Published) (w : PrivateCredential p.L) :=
  Pr{let b ← (p.pub.wallet w >>= verifyWalletObservation p.ctx p.pub.bp₂ p.pub.digest pairing)}[b = false]

theorem public_projection (V : Candidate) (p : Published) (w : PrivateCredential p.L) :
    failure pairing (project V) p ≤ honestFailure pairing p w + error V p w :=
  fromView p.pub pairing _ (V p) _ _ le_rfl le_rfl

theorem public_generation (A : Supplier) (p : Published) (x : BLSScalar)
    (key : p.base.issuer = x • p.pub.bp₂) (nd : ∀ a, pairing a p.pub.bp₂ = 0 → a = 0)
    (w : PrivateCredential p.L) (shown : p.pub.disclosedMatches w) (nym : p.pub.nymMatches w)
    (adm : p.pub.admitted w x) (hHT : tomHT ≠ 0) (entries : 0 < p.limbs * p.base.transfer.reps) :
    error (generate pairing A) p w ≤
      preparationSamplerLoss p.N + p.pub.stageLoss + failure pairing A p :=
  fromPair p.pub pairing (A p) x key nd _ _
    (p.pub.registeredFourEntryPrivacy w x shown nym adm hHT entries)

end Published

end DeviceBinding.AcceptedTranscript.G1.Adaptive
