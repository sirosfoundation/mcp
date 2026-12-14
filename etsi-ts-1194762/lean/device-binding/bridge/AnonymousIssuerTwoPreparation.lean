-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerJointDeployment

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 200000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration


variable {Nonce GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
variable {root : BbsEphRequest limbs N L}
namespace Deployment
open IssuerReceipt (numeratorLoss numerator_mass)

variable (d : Deployment root Nonce GT) (other : Fin 2 → Fin L → BLSScalar)
abbrev Secrets := Fin 2 → EnrollmentSecret
abbrev Credentials := IssuerReceipt.Reply × IssuerReceipt.Reply
abbrev WalletState := (Owner 2 0 → PublicKey) × Credentials
abbrev Holder (Nonce : Type) := Parameters → WalletState → Nonce → OracleComp (WalletClient 2) ByteArray

def publicKeys (keys : Secrets) : Fin 2 → PublicKey := honestPublicKey ∘ keys

noncomputable def messages (keys : Secrets) (i : Fin 2) :=
  enrolledMessages d.schema (publicKeys keys i) (other i)

/-- The signer exponent callback is external. A bad exponent is charged
even for a key draw not ultimately selected, provided it has positive
support. Each eligible signing scalar encodes the one registered point. -/
def badExponent (keys : Secrets) (t : Parameters) : Prop :=
  ∃ x ∈ support d.draw, ∃ i : Fin 2,
    let e := d.exponent x.x t.domain (d.messages other keys i)
    e = 0 ∨ x.x + e = 0

def badNumerator (keys : Secrets) (t : Parameters) : Prop :=
  ∃ i : Fin 2, Bm root.generators t.domain (d.messages other keys i) = 0

def incomplete (keys : Secrets) (t : Parameters) : Prop :=
  (keys 0).val = (keys 1).val ∨ d.badNumerator other keys t ∨ d.badExponent other keys t

theorem badNumerator_le (keys : Secrets) (last : root.scope.issuerSchema.getLast? = some 0)
    (Q : root.generators.Q1 ≠ 0) :
    Pr{let t ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (publicReads root) (fun _ => none)}[
      d.badNumerator other keys t] ≤ numeratorLoss + numeratorLoss := by
  rw [(publicReads_law root last).prEvent_eq]
  apply prEvent_bind_le_of_forall_le
  intro name
  rw [prEvent_map]
  refine le_trans ?_ (add_le_add (numerator_mass root Q (d.messages other keys 0))
    (numerator_mass root Q (d.messages other keys 1)))
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono_of_support
  rintro pair _ ⟨i,zero⟩
  fin_cases i
  · exact Or.inl zero
  · exact Or.inr zero

noncomputable def distribution (root : BbsEphRequest limbs N L) : ProbComp (Secrets × Parameters) := do
  let keys ← sampleHonestKeys 2
  Prod.mk keys <$> Signing.Table.run (fun _ => $ᵗ BindingDigest) (publicReads root) (fun _ => none)

noncomputable def exponentLoss : ENNReal :=
  Pr{let z ← distribution root}[d.badExponent other z.1 z.2]

noncomputable def preparationLoss : ENNReal :=
  ((p256Order - 1 : Nat) : ENNReal)⁻¹ + ((numeratorLoss + numeratorLoss) + d.exponentLoss other)

theorem incomplete_le (last : root.scope.issuerSchema.getLast? = some 0)
    (Q : root.generators.Q1 ≠ 0) :
    Pr{let z ← distribution root}[d.incomplete other z.1 z.2] ≤ d.preparationLoss other := by
  have dup : Pr{let z ← distribution root}[(z.1 0).val = (z.1 1).val] ≤
      ((p256Order - 1 : Nat) : ENNReal)⁻¹ := by
    have law : Prod.fst <$> distribution root =ᵈ sampleHonestKeys 2 := by
      unfold distribution
      rw [map_bind]
      conv_rhs => rw [← bind_pure (sampleHonestKeys 2)]
      apply _root_.EvalDistEq.bind_right
      intro ks
      simp only [Functor.map_map]
      exact OracleComp.EvalDistEq.map_const _ _
    have hit := law.prEvent_eq (fun k => (k 0).val = (k 1).val)
    rw [prEvent_map] at hit
    exact hit.trans_le duplicate_le
  have num : Pr{let z ← distribution root}[d.badNumerator other z.1 z.2] ≤ numeratorLoss + numeratorLoss := by
    unfold distribution
    apply prEvent_bind_le_of_forall_le
    intro keys
    rw [prEvent_map]
    exact d.badNumerator_le other keys last Q
  unfold incomplete preparationLoss exponentLoss
  exact (prEvent_or_le _ _ _).trans (add_le_add dup
    ((prEvent_or_le _ _ _).trans (add_le_add num le_rfl)))

noncomputable def before (_ : Parameters) (pk : Owner 2 0 → PublicKey) :
    OracleComp (IssueClient 2 0 L BlsG1) WalletState :=
  Prod.mk pk <$> issueBoth d.schema other pk

def chooseNone (_ : Parameters) (_ : Fin 2 → PublicKey) :
    OracleComp MixedPublicReads (Fin 0 → PublicKey) := pure Fin.elim0

variable [DecidableEq GT] (ports : PortsFor d) (p : Profile) (wallet : Holder Nonce)
noncomputable def two (t : Parameters) : Session L limbs N 2 0 Nonce WalletState :=
  d.session t ports p chooseNone (d.before other) wallet

theorem two_reg (t : Parameters) (pk : (d.two other ports p wallet t).I.PK) (n : Nonce) :
    let b := d.two other ports p wallet t
    let r := b.req p pk (b.encode n).val
    registerAnnexRequest b.spec r = some ((d.registration t).atNonce (d.encode n)) ∧
    (r.credentials.head?).map (·.schemaDigest) = some t.schemaBytes ∧
    b.spec.layout.layout.limbsSignedIndex = b.schema.deviceIndex := by
    have name (w : Octets) :
        ((d.template.withSingleSchemaDigest d.cred w).credentials.head?).map (·.schemaDigest) =
          some w := rfl
    exact ⟨d.request_registration t n,name t.schemaBytes,d.indexes⟩

end Deployment
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
