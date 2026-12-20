-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateFixture

/-! The issuer key and the holder's point use their respective public bases.
The equations below refer to the statement reconstructed by the wallet verifier. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential Socket.Credential.BbsSharp
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (o : Packet)

local notation "F" => front p d n hash o.points
local notation "S" => Front.statement (front p d n hash o.points)

/-- Precisely the keyed gate, before the three component verifications. -/
theorem keyedCheck_iff (x : BLSScalar) :
    keyedCheck p x o.points = true ↔
      p.issuerBase ≠ 0 ∧ p.issuer ≠ 0 ∧
      (S).issuerPublic = (keyedScheme S p.issuerBase).pk x ∧
      (S).B = x • (S).A := by
  exact decide_eq_true_iff

theorem accepted_key (H : Address → FieldWord) (x : BLSScalar)
    (accepted : verify p d n hash H x o = true) :
    (S).issuerPublic = (keyedScheme S p.issuerBase).pk x ∧
    (S).B = x • (S).A ∧ (S).g = p.holderBase ∧ p.issuerBase ≠ 0 ∧ p.issuer ≠ 0 := by
  simp only [verify, Bool.and_eq_true] at accepted
  obtain ⟨i,k,key,b⟩ := (keyedCheck_iff p d n hash o x).mp accepted.1.1.1.1
  exact ⟨key,b,rfl,i,k⟩

/-- At the fixture's key, the holder generator cannot replace the issuer
generator in the public-key equation. This is a functional regression only. -/
theorem Fixture.distinct_bases (b : Fixture.Basis) (v : Points) :
    let s := (front (Fixture.sharp b) d n hash v).statement
    s.issuerPublic = (keyedScheme s (Fixture.sharp b).issuerBase).pk (1 : BLSScalar) ∧
    (Fixture.sharp b).issuerBase ≠ s.g ∧ s.issuerPublic ≠ (1 : BLSScalar) • s.g := by
  have ne : (4 : BLSScalar) • b.g ≠ (1 : BLSScalar) • b.g :=
    fun h => (by decide : (4 : BLSScalar) ≠ 1) (b.cyclic.injective h)
  have diff : (4 : BLSScalar) • b.g ≠ b.g := by simpa only [one_smul] using ne
  exact ⟨(Fixture.ready b).issued.key, diff, ne⟩

end DeviceBinding.SharpDate
