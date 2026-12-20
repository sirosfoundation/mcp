-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayLoss
import DeviceBinding.SharedShaScalarLift

/-! Exact preimage counts at the three BBS# logical challenge slots.
Only the finite quotient equivalence is used from SharedShaScalarLift.
The calculation concerns uniform raw words, with no hypothesis about
the distribution of any concrete hash or a transcript-conditioned read. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential
open SharedShaXmd

/-- All three readers compare precisely these projected scalar values. -/
theorem incompatible (i : Fin 3) (a b : FieldWord) :
    (slots i).compat a b = false ↔ scalarAnswer b = scalarAnswer a := by
  have eq : scalarAnswer b = scalarAnswer a ↔ bbsScalarView a = bbsScalarView b := by
    rw [← scalarAnswer_val,← scalarAnswer_val]
    exact ⟨fun h => congrArg ZMod.val h.symm,fun h => ZMod.val_injective _ h.symm⟩
  simp only [eq,slots,slot1,decide_eq_false_iff_not,not_not]

theorem scalar_fibre (a : FieldWord) :
    (Finset.univ.filter (fun b : FieldWord => scalarAnswer b = scalarAnswer a)).card =
      scalarMaxQuot (residueOf a) + 1 := by
  have eq (b : FieldWord) :
      scalarAnswer b = scalarAnswer a ↔ residueOf b = residueOf a := by
    rw [Fin.ext_iff]
    change _ ↔ bbsScalarView b = bbsScalarView a
    rw [← scalarAnswer_val, ← scalarAnswer_val]
    exact ⟨congrArg ZMod.val,fun h => ZMod.val_injective _ h⟩
  simp_rw [eq]
  rw [← Fintype.card_subtype]
  simpa only [Fintype.card_fin] using (Fintype.card_congr (scalarQuotEquiv (residueOf a))).symm

theorem scalar_bound (a : FieldWord) :
    (Finset.univ.filter (fun b : FieldWord => scalarAnswer b = scalarAnswer a)).card ≤
      BbsDate.ell := by
  rw [scalar_fibre]
  exact Nat.succ_le_succ (Nat.div_le_div_right (Nat.sub_le _ _))

/-- The ceiling is attained. The incompatibility bound counts the centre
itself and all distinct words giving that same native scalar. -/
theorem scalar_maximum :
    (Finset.univ.filter (fun b : FieldWord => scalarAnswer b = scalarAnswer 0)).card =
      BbsDate.ell := by
  rw [scalar_fibre]
  rfl

theorem ell_exact : BbsDate.ell = 751432222019733946777019515646767042260 := by
  decide

noncomputable def scalarFee : ℝ≥0∞ :=
  (BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord

theorem scalar_fee (a : FieldWord) :
    Pr{let b ← $ᵗ FieldWord}[scalarAnswer b = scalarAnswer a] ≤ scalarFee := by
  rw [SampleableType.prEvent_uniformSample]
  exact ENNReal.div_le_div_right (Nat.cast_le.mpr (scalar_bound a)) _

theorem scalar_fee_tight :
    Pr{let b ← $ᵗ FieldWord}[scalarAnswer b = scalarAnswer 0] = scalarFee := by
  rw [SampleableType.prEvent_uniformSample,scalar_maximum]
  rfl

theorem scalar_fee_exact :
    scalarFee = (751432222019733946777019515646767042260 : ℝ≥0∞) / 2^384 := by
  rw [scalarFee, Fintype.card_fin,ell_exact]
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat]

theorem factor_loss (q : ℕ) : loss q = ((q : ℝ≥0∞) + 6) * scalarFee := by
  rw [loss,scalarFee,mul_div_assoc]

end DeviceBinding.SharpDate.Replay
