-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.IssuerDomainReplay
import DeviceBinding.SignedRawPublicExecution
import DeviceBinding.BbsSelectedPublicCollision

/-! Pre-issuance enrollment on the verifier's public SHA table. The issuer
and the continuation may depend on the result of the three setup queries. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open SharedShaXmd AuxiliaryXmd OracleComp OracleSpec

/-- Query the actual domain word before running the issuer, its signing
client and the verifier. Their raw queries continue on the same table. -/
def provisionIssuer {A : Type} (payload : ByteArray) (use : Nat → OracleComp Raw A) :
    OracleComp Raw A := do
  let word ← nativeExpand payload issuerDomainTag
  use (bbsScalarView word)

/-- Sample one public table for the whole run. The issuer can depend on the
word read during setup, which in turn can correlate with later public queries. -/
theorem provisionIssuer_public_execution {A : Type} {limbs reps : Nat} (fits : limbs * reps ≤ 65536)
    (payload : ByteArray) (use : Nat → OracleComp Raw A) :
    ∃ footprint : Finset ByteArray, ∀ keys : Finset ByteArray, footprint ⊆ keys →
      (($ᵗ (BbsWorldDraw limbs reps keys)) >>= fun z =>
        let domain := bbsScalarView (toFieldWord (fixedExpand (bbsOutsideBytes z.2) payload issuerDomainTag))
        simulateQ (Signing.Table.fixed (bbsPublicFunction z)) (use domain))
      =ᵈ Prod.fst <$> runPublic (provisionIssuer payload use) (fun _ => none) := by
  obtain ⟨footprint, law⟩ := signedRaw_public_execution fits (provisionIssuer payload use)
  refine ⟨footprint, fun keys incl => ?_⟩
  refine EvalDistEq.trans ?_ (law keys incl)
  apply _root_.EvalDistEq.bind_right
  intro z
  simp only [provisionIssuer, simulateQ_bind, nativeExpand_fixed, pure_bind, bbsPublicFunction,
    issuerDomain_replay fits]
  exact EvalDistEq.rfl

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
