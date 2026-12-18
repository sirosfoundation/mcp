-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecMasks
import Socket.Credential.SharpVecTypes

/-! The entire ordered vector is hidden jointly under independent
uniform opening coins. All coordinates use the same public generators.
A representation of a message term in the blinding base is used only
to prove the change of variables. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {F G Ω : Type} {L N D : ℕ} [Field F] [AddCommGroup G] [Module F G]

def zeroCommitments (b : Bases G L) (rho : Fin N → F) : Fin N → G :=
  fun i => rho i • b.pg.Y1

theorem commit_translation (b : Bases G L) (u : Layout L N D) (m : Fin L → F)
    (span : Function.Surjective (fun z : F => z • b.pg.Y1)) :
    ∃ delta : Fin N → F, ∀ rho : Fin N → F,
      commits b u m rho = zeroCommitments b (delta + rho) := by
  choose delta hd using fun i => span (m (u.pos i) • b.pg.Y0)
  refine ⟨delta,fun rho => ?_⟩
  funext i
  change m (u.pos i) • b.pg.Y0 + rho i • b.pg.Y1 = (delta i + rho i) • b.pg.Y1
  rw [add_smul]
  exact congrArg (· + rho i • b.pg.Y1) (hd i).symm

theorem commitments_law [SampleableType (Fin N → F)] (b : Bases G L)
    (u : Layout L N D) (m : Fin L → F)
    (span : Function.Surjective (fun z : F => z • b.pg.Y1))
    (k : (Fin N → G) → ProbComp Ω) :
    (do let rho ← $ᵗ (Fin N → F); k (commits b u m rho)) =ᵈ
      (do let rho ← $ᵗ (Fin N → F); k (zeroCommitments b rho)) := by
  obtain ⟨delta,h⟩ := commit_translation b u m span
  simp only [h]
  exact PS.uniform_bind (Equiv.addLeft delta) (fun rho => k (zeroCommitments b rho))

theorem nonzero_coord (b : Bases G L)
    (span : Function.Surjective (fun z : F => z • b.pg.Y1))
    (nz : b.issuerBase ≠ 0) (Y : G) (hy : Y ≠ 0) :
    ∃ u : Fˣ, (u : F) • b.issuerBase = Y := by
  obtain ⟨a,ha⟩ := span b.issuerBase
  obtain ⟨t,ht⟩ := span Y
  change a • b.pg.Y1 = b.issuerBase at ha
  change t • b.pg.Y1 = Y at ht
  have na : a ≠ 0 := by
    intro e
    exact nz (by rw [← ha,e,zero_smul])
  have nt : t ≠ 0 := by
    intro e
    exact hy (by rw [← ht,e,zero_smul])
  refine ⟨Units.mk0 (t * a⁻¹) (mul_ne_zero nt (inv_ne_zero na)),?_⟩
  change (t * a⁻¹) • b.issuerBase = Y
  rw [← ha,mul_smul,inv_smul_smul₀ na,ht]

end DeviceBinding.SharpVec.Privacy
