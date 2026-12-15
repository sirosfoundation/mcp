-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateRelease
import DeviceBinding.DateRetarget

/-! # Public common output of an individual signed DATE coordinate

Only the proof and wide answer are retained along with both commitments.
The placeholder digest below is never hashed or used to select a cell.
The actual observers use the distinct issuer-specific digests. -/

namespace DeviceBinding.DateComparison.Six.Transfer

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Atom := Points × Payload
abbrev Coins := Fin 2 → BLSScalar


def project (z : Option BReport) : Option Atom := do
  let (_,r) ← z
  let o ← r.1.1
  pure (o.1.statement.fields.commitments,o.1.dateProof,o.2 1)

variable (p : Parameters) (M : Record) (i : Nonce)

def points (r : Coins) : Points := PS.commitments p.ped (config p).pos M r
def dummy (r : Coins) : Points := fun j => r j • p.ped.Y1

noncomputable def realPart (r : Coins) : ProbComp Payload :=
  PSDate.Privacy.date (config p).date p.ped
    ⟨points p M r (config p).date.position,0,pluginNonce i⟩ p.cyclic
    (M 1,r (config p).date.position)

noncomputable def modelPart (v : Points) : ProbComp Payload :=
  PSDate.Privacy.dateSimulator (config p).date p.ped
    ⟨v (config p).date.position,0,pluginNonce i⟩ p.cyclic

noncomputable def source : ProbComp Atom := do
  let r ← $ᵗ Coins
  let t ← realPart p M i r
  pure (points p M r,t)

noncomputable def surrogate : ProbComp Atom := do
  let r ← $ᵗ Coins
  let t ← modelPart p i (dummy p r)
  pure (dummy p r,t)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
open ENNReal

theorem missing (ready : (DatePm.Ordered.ps p).Ready M)
    (num : Bm p.gen p.domain M ≠ 0) :
    Pr{let z ← bView p M (pure i) e (fun _ => none)}[project z = none] ≤
      (2 ^ 250 : ℝ≥0∞)⁻¹ := by
  have H := bReleased p M (pure i) e (fun _ => none) ready num ∅
    (fun _ _ _ h => nomatch h)
  rw [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div,zero_add] at H
  refine (prEvent_mono _ _ _ ?_).trans H
  rintro z absent ⟨n,r,o,rfl,ho,_⟩
  simp [project,ho] at absent

end DeviceBinding.DateComparison.Six.Transfer
