-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmPairedDisjoint
import DeviceBinding.PSDatePmIssuerCompare

/-! # Two real raw inputs for both single-issuer experiments

The first committed date differs, while both holders use the same
public disclosure and scoped pseudonym. The comparison is within each
scheme separately. Issuance, refusals and cache behavior are retained. -/

namespace DeviceBinding.DatePm.Disjoint
open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable (p : Parameters)
variable {GT T : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    [DecidableEq (PSDatePm.Address GT 6 3 1)] [SampleableType T]
    (pack : T → PluginNonce) (hd : BindingDigest)

def basis : {b : BlsG1 // b ≠ 0} :=
  ⟨p.ped.Y1,fun h => one_ne_zero (α := BLSScalar) (p.cyclic.injective (by simp [h]))⟩

theorem privateDates :
    ∃ M V : Fin 6 → BLSScalar,
      M 0 = V 0 ∧ M 1 ≠ V 1 ∧
      (ps p).Ready M ∧ (ps p).Ready V ∧ Bm p.gen p.domain M ≠ 0 ∧
      Bm p.gen p.domain V ≠ 0 ∧ (ps p).polynomial M = (ps p).polynomial V ∧
      (∀ draw digest direct, observation p M draw digest direct =ᵈ observation p V draw digest direct) ∧
      ((ps p).playIssued e (basis p) p.cyclic M pack hd (ps p).tapes =ᵈ
        (ps p).playIssued e (basis p) p.cyclic V pack hd (ps p).tapes) ∧
      ((ps p).playIssued e (basis p) p.cyclic M pack hd ((ps p).directTapes (by decide)) =ᵈ
        (ps p).playIssued e (basis p) p.cyclic V pack hd ((ps p).directTapes (by decide))) := by
  obtain ⟨M,V,show0,diff,ready,rv,num,nv,ny⟩ := twoFeasible p
  have eq : M ∘ (ps p).rev = V ∘ (ps p).rev := funext (fun _ => show0)
  exact ⟨M,V,show0,diff,ready,rv,num,nv,ny,
    fun draw digest direct => issuedTwo p M draw digest direct ready num V rv nv show0 ny,
    (ps p).issued_compare e (basis p) p.cyclic M pack hd V ready rv p.cyclic.surjective eq ny,
    (ps p).issued_compare_direct e (basis p) p.cyclic M pack hd V ready rv p.cyclic.surjective eq ny⟩

end DeviceBinding.DatePm.Disjoint
