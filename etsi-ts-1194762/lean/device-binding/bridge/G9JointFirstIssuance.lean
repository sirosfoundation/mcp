-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointWireReadback
import RegisteredSchemaRouter
import DeviceBinding.AnonymousTwoEnrollmentIssuance

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8200

open DeviceBinding.AnonymousEnrollment

variable {limbs n L : Nat} {State : Type}
variable (base : BbsEphRequest limbs n L) (bp2 : BlsG2)
variable (key : Material base bp2) (pol : RegisteredIssuerPolicy L)
variable (sign : Signing L) (pre : Before L State)

private theorem prior_cons (pivot a : ByteArray) (v : BindingDigest) (l : RawSHA.QueryLog) :
    Prior pivot (⟨a,v⟩ :: l) ↔ a = pivot ∨ Prior pivot l := by
  simp [Prior]

/-- The mandatory registration reads are disjoint from any BBS B1 cell.
Only the adaptive phase-one client and its signer can hit it before the nonce. -/
theorem prior_issuance_iff (H : PublicSHA) (text : ByteArray)
    (tail : base.scope.issuerSchema.getLast? = some 0) :
    let pivot := cell H 0 text
    let name := H (registeredSchemaAddress base.scope.issuerSchema)
    let d := bbsScalarView
      (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag))
    Prior pivot (tableQueryLog (setup base bp2 key pol sign pre) H) ↔
      Prior pivot (tableQueryLog (issueRun pol (sign key.scalar d) (pre name d) []) H) := by
  intro pivot name d
  have sch : registeredSchemaAddress base.scope.issuerSchema ≠ pivot :=
    ((registeredSchema_ne_xmd_keys _ text (mixedScalarDST 0)
      (registeredSchemaAddress_tail _ tail) (by decide)).2 _ 1).symm
  have seed (m : ByteArray) : b0Key m issuerDomainTag ≠ pivot :=
    b0Key_ne_blockKey_normalized m issuerDomainTag (mixedScalarDST 0) _ _ (by decide) (by decide)
  have blk (b : Nat) (r : UInt8) : blockKey b r issuerDomainTag ≠ pivot := by
    intro eq
    have e := congrArg ByteArray.size eq
    simp only [pivot,FourEntry.cell,firstAddress,blockKey_size] at e
    exact (by decide : 34 + issuerDomainTag.size ≠ 34 + (mixedScalarDST 0).size) e
  simp only [setup,domainCalls,bind_assoc,pure_bind,tableQueryLog_query_bind]
  simp only [prior_cons,sch,seed,blk,false_or]
  rw [tableQueryLog_bind,tableQueryLog_pure,List.append_nil]
  rfl

private theorem no_calls {A : Type} (P : OracleComp RawSHA A) (H : PublicSHA)
    (bound : IsQueryBoundP P (fun _ => True) 0) : tableQueryLog P H = [] := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind _ _ _ =>
    rw [isQueryBoundP_query_bind_iff] at bound
    exact (bound.1.resolve_left (by simp) |>.false).elim

/-- A concrete one-query issuer client. The exponent is the socket's
external deterministic callback, indexed here by scalar, domain and vector. -/
def one (M : Message L) : Before L (Option Signature) :=
  fun _ _ => (Issuance L).query (.inr M)

abbrev ExpSource (L : Nat) := BLSScalar → BLSScalar → (Fin L → BLSScalar) → BLSScalar
variable (exp : ExpSource L) (M : Message L)

def coreSigning : Signing L := fun x d m =>
  pure (checkedBbsSign base.generators d x (exp x d m) m)

local notation "First" => setup base bp2 key pol (coreSigning base exp) (one M)

/-- For this ordinary first call the BBS prefix veto is never triggered.
This says nothing about whether the candidate sibling will be accepted. -/
theorem first_available (H : PublicSHA) (text : ByteArray)
    (tail : base.scope.issuerSchema.getLast? = some 0) :
    ¬ Prior (cell H 0 text) (tableQueryLog First H) := by
  apply mt (prior_issuance_iff base bp2 key pol (coreSigning base exp) (one M) H text tail).mp
  have zero (a : BindingDigest) (d : BLSScalar) :
      tableQueryLog (issueRun pol (coreSigning base exp key.scalar d) (one M a d) []) H = [] := by
    apply no_calls
    exact issueRun_budget _ _ _ _ 0 1 0
      ((isQueryBoundP_query_iff _ _ _).mpr (by simp))
      ((isQueryBoundP_query_iff _ _ _).mpr (by simp))
      (fun _ => isQueryBoundP_pure _ _ _)
  rw [zero]
  simp [Prior]

/-- The selected domain is read from the same public table. Signing success
for an admissible message with the ordinary guards yields a concrete,
verifying signature and exactly the corresponding successful raw record. -/
theorem first_issued (H : PublicSHA) (admitted : pol.admits M)
    (guard :
      let d : BLSScalar := bbsScalarView
        (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag))
      let xs := fun i => pol.encode (M i)
      let e := exp key.scalar d xs
      e ≠ 0 ∧ key.scalar + e ≠ 0 ∧ Bm base.generators d xs ≠ 0) :
    let a := run First H
    ∃ sig : Signature, a.state = some sig ∧ a.signed = [(M,sig)] ∧
      SigEq base.generators (a.domain : BLSScalar) key.scalar
        (fun i => pol.encode (M i)) sig.1 sig.2 := by
  let d : BLSScalar := bbsScalarView
    (toFieldWord (fixedExpand H (bytes (configuredDomainPayload base)) issuerDomainTag))
  let xs := fun i => pol.encode (M i)
  let e := exp key.scalar d xs
  have nz : key.scalar ≠ 0 := by
    intro eq
    exact key.nz (by rw [eq,zero_smul]; rfl)
  let sig : Signature := ((key.scalar + e)⁻¹ • Bm base.generators d xs,e)
  have signed := checkedBbsSign_success base.generators d key.scalar e xs
      nz guard.1 guard.2.1 guard.2.2
  have answer : issueCall pol (coreSigning base exp key.scalar d) M = pure (some sig) := by
    rw [issueCall,ite_eq_left admitted]
    exact congrArg pure signed.1
  have step (a : BindingDigest) :
      issueRun pol (coreSigning base exp key.scalar d) (one M a d) [] =
        pure (some sig,[(M,sig)]) := by
    simp only [issueRun,one,simulateQ_spec_query]
    change (do let r ← issueCall pol (coreSigning base exp key.scalar d) M
               pure (r,remember M r [])) = _
    rw [answer,pure_bind]
    rfl
  rw [setup_exact]
  refine ⟨sig,?_,?_,signed.2⟩
  · exact congrArg Prod.fst (congrArg (fun P => run P H)
      (step (H (registeredSchemaAddress base.scope.issuerSchema))))
  · exact congrArg Prod.snd (congrArg (fun P => run P H)
      (step (H (registeredSchemaAddress base.scope.issuerSchema))))

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
