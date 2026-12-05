-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AcceptedBbsEphPort

/-! # A relying party's target on the original credential

The signed selector is a disclosure of the selected credential in a fixed
issuer and schema. The application supplies the expected index and scalar
from enrollment, prior to reading the presentation. Missing or different
values reject. This policy is opt-in. The device verifier alone does not
identify a relying-party account.
-/

namespace DeviceBinding.AcceptedTranscript
open Socket CanonicalFourSlot

variable {limbs coreCount L : Nat} {r : BbsEphRequest limbs coreCount L}

/-- Read the verifier-mapped scalar at this signed index on the original
presentation, before extracting any witness or selecting a replay. -/
def accountDisclosureMatches (index : Fin L) (expected : BLSScalar) (o : BbsEphOutput r) : Bool :=
  ((o.retained.credentialMatch.disclosures.find? (fun entry => entry.1 == index)).map Prod.snd) ==
    some expected

theorem accountDisclosureMatches_iff (index : Fin L) (expected : BLSScalar) (o : BbsEphOutput r) :
    accountDisclosureMatches index expected o = true ↔
      (index, expected) ∈ bbsSocketDisclosures L o.bbs.statement := by
  obtain ⟨_, _, _, _, _, _, _, _, _, disclosures, _⟩ := readBbsVerifierInput_original o.bbsRead
  have lookup (i : Fin L) : o.bbs.statement.disclosed.getD i.val none =
      (o.retained.credentialMatch.disclosures.find? (fun e => e.1 == i)).map Prod.snd := by
    rw [disclosures]
    simp
  constructor
  · intro h
    apply List.mem_filterMap.mpr
    refine ⟨index, by simp, ?_⟩
    rw [lookup]
    have eq := beq_iff_eq.mp h
    change (o.retained.credentialMatch.disclosures.find? _).map Prod.snd = some expected at eq
    rw [eq]
    rfl
  · intro h
    obtain ⟨i, _, found⟩ := List.mem_filterMap.mp h
    cases hv : o.bbs.statement.disclosed.getD i.val none with
    | none => rw [hv] at found; cases found
    | some value =>
      rw [hv] at found
      cases Option.some.inj found
      apply beq_iff_eq.mpr
      exact (lookup index).symm.trans hv

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) (bp2 : BlsG2)
variable (otherScalar : Fin 2 → ScalarVerifierPort (BbsEphOutput r))
variable {I : Issuer BLSScalar BlsG1 L} (issuer : I.PK)
variable (honestKey : ∀ k, issuer = I.pk k → r.issuer = I.sk k • bp2)
variable (nondegenerate : ∀ point : BlsG1, pairing point bp2 = 0 → point = 0)
variable (otherPlugins : (i : Fin 2) → ScalarPluginPort (otherScalar i) r.pedersen)
variable (outsideChecks : BbsEphOutput r → Bool)

/-- Enforcing the registered value alongside all existing checks makes
the exact same pair available in the core port's disclosure list. -/
theorem checkedAccount_coreDisclosure (index : Fin L) (expected : BLSScalar) (o : BbsEphOutput r) :
    let v := bbsEphPreNonceVerifier (r := r) pairing bp2 otherScalar issuer honestKey nondegenerate
      otherPlugins (fun out => outsideChecks out && accountDisclosureMatches index expected out)
    v.ok o = true → (index, expected) ∈ v.core.disclosed ((v.scalar 0).statement o) := by
  intro v accepted
  have matched := (Bool.and_eq_true_iff.mp accepted).2
  change (index, expected) ∈ bbsSocketDisclosures L ((BbsPortStatement.ofNative L coreCount
    o.bbs.statement).native r.bbsPortRequest)
  rw [(readBbsVerifierInput_fitsPort o.bbsRead).2]
  exact (accountDisclosureMatches_iff index expected o).mp matched

end DeviceBinding.AcceptedTranscript
