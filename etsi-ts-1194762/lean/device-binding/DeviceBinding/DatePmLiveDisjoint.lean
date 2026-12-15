-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DatePmSeparateBoth
import DeviceBinding.BbsDrawOne
import DeviceBinding.BbsDatePmDirect
import DeviceBinding.DatePmNumbers

/-! # One actual BBS draw and the disjoint packet

For each admitted vector the issuer first signs or refuses. Only
on success is the nonce drawn. The typed issuer uses a fresh uniform
exponent, with no modeled deployment signing hash. The failure event
counts every refusal and subsequent abort or verification failure. -/

namespace DeviceBinding.DatePm.Disjoint
open AcceptedTranscript AcceptedTranscript.FourWallet Socket Socket.Credential Star
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
open AnonymousEnrollment
variable (p : Parameters) (n : Nonce)

open OracleComp OracleSpec ENNReal
open BbsDatePm.Config (empty)
variable (M : Fin 6 → BLSScalar) (draw : ProbComp Nonce)
  (digest : Nonce → BindingDigest) (direct : Bool)
abbrev Data := Nonce × BbsDatePm.Config.View 6 3 2 BLSScalar

noncomputable def afterSign (a : BlsG1) (e : BLSScalar) : ProbComp Data := do
  let nonce ← draw
  let c := bbs p nonce
  let masks := if direct then c.directMasks (by decide)
    else ($ᵗ Pseudonym.Openings BLSScalar 2)
  Prod.mk nonce <$> c.attempt (single p nonce M (digest nonce)) (witness p nonce M a e) masks empty

noncomputable def firstAttempt :=
  BbsDraw.issue p.gen p.domain p.x M (afterSign p M draw digest direct)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def allGood := BbsDraw.succeeds p.gen p.domain p.x M
  (fun z : Data => (bbs p z.1).Verified pair z.2)

theorem signedAttempt (ready : (ps p).Ready M) (num : Bm p.gen p.domain M ≠ 0) :
    Pr{let z ← firstAttempt p M draw digest direct}[¬ allGood p M pair z] ≤
      2 / (blsOrder : ℝ≥0∞) + (BbsDate.Config.Single.allowance 5 3 +
        if direct then 0 else (blsOrder : ℝ≥0∞)⁻¹) := by
  refine BbsDraw.single p.gen p.domain p.x M (afterSign p M draw digest direct)
    (fun z : Data => (bbs p z.1).Verified pair z.2) p.x_ne num _ ?_
  intro a e ne sig
  unfold afterSign
  apply prEvent_bind_le_of_forall_le
  intro nonce
  have reg := registered p nonce M (digest nonce)
  have ok := eligible p nonce M (digest nonce) a e ready ne num sig
  have seed := valid p nonce M (digest nonce) a e ready
  cases direct
  · rw [prEvent_map]
    exact (bbs p nonce).completeness _ _ pair reg p.x ok seed
  · simp only [prEvent_map,ite_true,add_zero]
    exact (bbs p nonce).directComplete _ _ pair (by decide) reg p.x ok seed

theorem failure (ready : (ps p).Ready M) (num : Bm p.gen p.domain M ≠ 0) :
    Pr{let z ← firstAttempt p M draw digest direct}[¬ allGood p M pair z] ≤
      (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  refine (signedAttempt p M draw digest direct pair ready num).trans
    (le_trans (add_le_add le_rfl (add_le_add le_rfl ?_)) (six 3 (by decide)))
  split <;> simp

end DeviceBinding.DatePm.Disjoint
