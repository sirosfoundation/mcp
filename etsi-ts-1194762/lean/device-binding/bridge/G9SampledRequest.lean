-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledRelease
import DeviceBinding.FourWalletIssuer

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace Sampled

variable {limbs n L : ℕ} {State : Type}

/-- Replace the template issuer with the sampled public point as well
as replacing its digest. Registration uses the resulting body context.
This is the A.7.1 request projection, not acceptance of an honest proof. -/
theorem sampled_registers (base : BbsEphRequest limbs n L)
    (template : AnnexPresentationRequest) (cred : AnnexCredentialRequest)
    (reg : AnnexRequestRegistration base template) (single : template.credentials = [cred])
    (pk : PublicPoint) (a : Record L State) :
    let named := requestAt template (credential cred pk) a
    let cfg := atSetup (registered base pk) template (credential cred pk) a
    ∃ r, registerAnnexRequest cfg named = some r := by
  intro named cfg
  have previous := reg.widths
  unfold AnnexPresentationRequest.checkWidths at previous
  simp only [single, List.length_cons, List.length_nil, List.all_cons, List.all_nil,
    Bool.and_true] at previous
  have old := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp previous).2).1).1
  have atZero : reg.entry.credential = 0 := by
    have hi := reg.issuer
    rw [single] at hi
    cases index : reg.entry.credential with
    | zero => rfl
    | succ k => simp [index] at hi
  have size : (wire pk).length = 96 := FourWallet.issuerKey_length pk.val
  have len : (octets (be 32 a.schema.val)).length = 32 := by simp [octets,be_size]
  suffices next : Nonempty (AnnexRequestRegistration cfg named) by
    obtain ⟨r⟩ := next
    exact ⟨r,r.read⟩
  refine ⟨⟨reg.entry, ?_, reg.entryAt, reg.deviceId, reg.credential, reg.attributeMatches,
    reg.params, rfl, reg.pluginIds, ?_, ?_⟩⟩
  · simpa [named,requestAt,AnnexPresentationRequest.checkWidths,
      AnnexPresentationRequest.withSingleSchemaDigest,credential,size,len,old.1,old.2.1,
      Bool.and_eq_true,decide_eq_true_eq] using previous
  · have eq := reg.disclosureCounts
    rw [single] at eq
    exact eq
  · rw [atZero]
    rfl

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
