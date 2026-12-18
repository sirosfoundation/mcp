-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateRecovered

/-! Two replies on the same honest coins test the core and holder readers.
This is a deterministic check. No probability of obtaining a pair is used. -/

namespace DeviceBinding.SharpDate
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential.BbsSharp
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (t : Coins) (rho : BLSScalar) (tape : Tape d)

local notation "O" => wallet p d n hash (fun _ => 1) cyclic w t rho tape
local notation "Q" => wallet p d n hash (fun _ => 0) cyclic w t rho tape
local notation "S" => prepare p w t n rho

theorem test_core (x : BLSScalar) (ok : Eligible p d w t rho x) :
    (compact S).TranscriptPair S (O).validity (Q).validity ∧
    (holderCompact S).TranscriptPair S (O).holder (Q).holder ∧
    read (O).validity (Q).validity = secrets w t rho ∧
    holderRead (O).holder (Q).holder = w.holder + t.shift := by
  obtain ⟨a,dn,_⟩ := keyed p w t n rho x ok.issued
  have diff : scalarAnswer 1 ≠ scalarAnswer 0 := by decide
  refine ⟨honest_pair S (secrets w t rho) t.mask _ _
    (represents_honest p w t n rho) ⟨a,dn⟩ diff,?_,?_,?_⟩
  · exact ⟨decide_eq_true ok.issued.holderBase,decide_eq_true ok.issued.holderBase,
      (honest_holder_first S (w.holder + t.shift) t.holderMask (scalarAnswer 1) rfl).trans
        (honest_holder_first S (w.holder + t.shift) t.holderMask (scalarAnswer 0) rfl).symm,diff⟩
  · change (scalarAnswer 1 - scalarAnswer 0)⁻¹ •
      ((t.mask + scalarAnswer 1 • secrets w t rho) -
       (t.mask + scalarAnswer 0 • secrets w t rho)) = _
    rw [add_sub_add_left_eq_sub, ← sub_smul, inv_smul_smul₀ (sub_ne_zero.mpr diff)]
  · change (scalarAnswer 1 - scalarAnswer 0)⁻¹ *
      ((t.holderMask + scalarAnswer 1 * (w.holder + t.shift)) -
       (t.holderMask + scalarAnswer 0 * (w.holder + t.shift))) = _
    rw [add_sub_add_left_eq_sub, ← sub_mul, inv_mul_cancel_left₀ (sub_ne_zero.mpr diff)]

end DeviceBinding.SharpDate
