-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecPoints
import DeviceBinding.SharpVecProtocol
import DeviceBinding.SharpVecSign

/-! The holder's actual preparation has the public point law jointly
with the revealed projection. The continuation may recompute a digest
from the actual vector and decide whether to release a packet. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (w : Honest.Credential L)

def blank (shift : BLSScalar) (r₁ r₂ : BLSScalarˣ) : Honest.Coins L N :=
  ⟨r₁,r₂,shift,0,0⟩

def revealed : Fin D → BLSScalar := w.value ∘ p.layout.rev

theorem wallet_identity (x : BLSScalar) (issued : Honest.Issued p.bases w x)
    (t : Honest.Coins L N) (rho : Fin N → BLSScalar) :
    Honest.walletPoints p.bases p.layout w t rho =
      keyedPoints p.bases p.layout w.value w.holder x w.tag (Honest.numerator p.bases w)
        rho t.shift t.r₁ t.r₂ := by
  have B := (Honest.keyed p.bases x p.layout w t rho issued).2.2
  simp only [Honest.walletPoints] at B
  simp only [Honest.walletPoints,keyedPoints,B]

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

theorem points_law {Ω : Type} (x : BLSScalar)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (key : p.issuer = x • p.bases.issuerBase) (base : p.bases.issuerBase ≠ 0)
    (issued : Honest.Issued p.bases w x)
    (k : Points BlsG1 N → ProbComp Ω) :
    (do
      let rho ← $ᵗ (Fin N → BLSScalar)
      let shift ← $ᵗ BLSScalar
      let r₁ ← $ᵗ BLSScalarˣ
      let r₂ ← $ᵗ BLSScalarˣ
      k (Honest.walletPoints p.bases p.layout w (blank shift r₁ r₂) rho)) =ᵈ
      (samplePoints p.bases p.issuer N >>= k) := by
  have hn : Honest.numerator p.bases w ≠ 0 := by
    rw [← issued.signature]
    exact smul_ne_zero issued.factor issued.tag
  simp only [wallet_identity p w x issued]
  exact keyed_law p.bases p.issuer p.layout w.value w.holder x w.tag (Honest.numerator p.bases w)
    key cyclic.surjective base issued.tag hn k

end DeviceBinding.SharpVec.Privacy
