-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerJointIssuance

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (embed resolve_embed)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace IssuerReceipt

variable {bp2 : BlsG2} {honest controlled : Nat} {A K : Type}

/-- Retain the former key sampler's scalar law whenever all its key
representations carry the registered bytes. The separately installed
domain is discarded. No key is selected by a test against the table. -/
def scalarLaw (draw : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
    (wire : ∀ k, (key k).publicKey.wire = base.scope.issuerKey) :
    ProbComp (Scalar base bp2) :=
  (fun k => ⟨(key k).scalar, (key k).nonidentity, wire k⟩) <$> draw

theorem scalarLaw_projection (draw : ProbComp K) (key : K → ConfiguredBbsSigningKey (base.issuerSetup bp2))
    (wire : ∀ k, (key k).publicKey.wire = base.scope.issuerKey) :
    Scalar.x <$> scalarLaw draw key wire = (fun k => (key k).scalar) <$> draw := by
  rw [scalarLaw,Functor.map_map]

variable (reg : Registry honest controlled) (schema : Schema L base.transfer.bx limbs)
variable (e : Exponent L) (prior : OracleComp MixedPublicReads A) (draw : ProbComp (Scalar base bp2))
variable (owner : Owner honest controlled) (messages : Fin L → BLSScalar)

abbrev Reply := Option (BlsG1 × BLSScalar)

/-- One caller-supplied vector. The ordinary admission checks remain active. -/
def firstClient (who : Owner honest controlled) (m : Fin L → BLSScalar)
    (_ : A) (_ : Octets) (_ : BLSScalar) (_ : Owner honest controlled → PublicKey) :
    OracleComp (IssueClient honest controlled L BlsG1) Reply :=
  (IssueClient honest controlled L BlsG1).query (.inr (who,m))

noncomputable def firstResult (x : Scalar base bp2) (d : BLSScalar) :
    Reply × List (Issuance reg schema) :=
  match admit reg schema d owner messages with
  | none => (none, [])
  | some entry =>
    match checkedBbsSign base.generators d x.x (e x.x d entry.record.messages) entry.record.messages with
    | none => (none, [])
    | some sig => (some sig, [entry])

private theorem firstStep (a : A) (x : Scalar base bp2) (d : BLSScalar) :
    directPhase reg schema e (firstClient owner messages a) x d =
      pure (d, firstResult reg schema e owner messages x d) := by
  simp only [directPhase,firstClient,simulateQ_spec_query,issueStep,directIssuer,id_eq,firstResult]
  cases aok : admit reg schema d owner messages with
  | none => simp only [StateT.run_pure,pure_bind]
  | some entry =>
    cases reply : checkedBbsSign base.generators d x.x (e x.x d entry.record.messages) entry.record.messages <;>
      simp only [reply,StateT.run_bind,StateT.run_modify,StateT.run_pure,pure_bind]

/-- The measured first issuance retains the prior state, actual issuer
draw, native domain, signature or refusal and exact successful record.
There is no conditioning on success or on a domain match. -/
theorem first_marginal (cache : SharedShaXmd.Cache) :
    forget reg schema <$> runMixedPublic
      (joint reg schema e prior draw (firstClient owner messages)) cache =ᵈ
      runMixedPublic (do
        let a ← prior
        let x ← liftComp draw MixedPublicReads
        let d ← domainRead base
        pure (a,x,some (d, firstResult reg schema e owner messages x d))) cache := by
  have law := joint_marginal reg schema e prior draw (firstClient owner messages) cache
  simpa only [reference,firstStep,pure_bind] using law

/-- In particular, an admitted enrolled vector satisfying the standard
BBS signing guards yields a signature and one record under that domain.
No claim on how often those guards or a later presentation succeed. -/
theorem first_enrolled (x : Scalar base bp2) (d : BLSScalar) (other : Fin L → BLSScalar)
    (guard : let m := enrolledMessages schema (reg.publicKey owner) other
      e x.x d m ≠ 0 ∧ x.x + e x.x d m ≠ 0 ∧ Bm base.generators d m ≠ 0) :
    let m := enrolledMessages schema (reg.publicKey owner) other
    ∃ (s : BlsG1 × BLSScalar) (row : Issuance reg schema),
      firstResult reg schema e owner m x d = (some s, [row]) ∧
      row.owner = owner ∧ row.record.domain = d ∧ row.record.messages = m ∧
      SigEq base.generators d x.x m s.1 s.2 := by
  intro m
  have nz : x.x ≠ 0 := by
    intro zero
    exact x.valid (by rw [zero,zero_smul]; rfl)
  obtain ⟨row,ok⟩ := admit_enrolledMessages reg schema d owner other
  obtain ⟨who,domain,vector⟩ := admit_exact ok
  have signed := checkedBbsSign_success base.generators d x.x (e x.x d m) m
    nz guard.1 guard.2.1 guard.2.2
  refine ⟨((x.x + e x.x d m)⁻¹ • Bm base.generators d m,e x.x d m),row,?_,who,domain,vector,signed.2⟩
  change admit reg schema d owner m = some row at ok
  change row.record.messages = m at vector
  simp only [firstResult,ok,vector,signed.1]

end IssuerReceipt
end DeviceBinding.AnonymousEnrollment.Search.Runtime
