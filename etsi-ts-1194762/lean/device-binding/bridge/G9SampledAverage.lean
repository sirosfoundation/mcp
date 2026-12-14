-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledFixed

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

variable {Z : Type} (base : BbsEphRequest limbs n L) (bp2 : BlsG2)
    (keys : ProbComp (Secret bp2)) (pol : RegisteredIssuerPolicy L)
    (sign : Signing L) (tapes : ProbComp Z)
    (H : Z → PublicSHA) (pre : Z → PublicPoint → Before L State)
    (suffix : Z → PublicPoint → Record L State → ProbComp (Guess L))

local notation "Monitor(" w ")" => monitor base bp2 pol sign (pre w) (H w) (suffix w)
local notation "Forge(" w ")" => forgeGame base bp2 keys pol sign (pre w) (H w) (suffix w)
local notation "Key(" w ")" => keyGame base bp2 keys pol sign (pre w) (H w) (suffix w)

/-- The only interchange of draws is between the issuer and the original
tape. The tape includes the nonce and the two public random tables.
All of the signer's reads and all public replay choices use that tape. -/
theorem average_bound (fail : Secret bp2 → ProbComp Bool)
    (candidates : Secret bp2 → ProbComp (Candidates L)) (loss : ℝ≥0∞)
    (fixed : ∀ x, Pr{let b ← fail x}[b = true] ≤
      Pr{let z ← candidates x}[other base.generators base.pedersen pol z] + loss +
      Pr{let b ← tapes >>= fun w => Monitor(w) x}[b = true]) :
    Pr{let b ← keys >>= fail}[b = true] ≤
      otherLoss base.generators base.pedersen pol (keys >>= candidates) + loss +
      (adv (tapes >>= fun w => Forge(w)) + adv (tapes >>= fun w => Key(w))) := by
  let tests := fun x => tapes >>= fun w => Monitor(w) x
  have one := prEvent_bind_le_add3 keys fail candidates tests (· = true)
    (other base.generators base.pedersen pol) (· = true) loss (fun x _ => fixed x)
  refine one.trans (add_le_add (add_le_add (other_games _ _ _ _) le_rfl) ?_)
  have swap := OracleComp.EvalDistEq.bind_bind_swap keys tapes (fun x w => Monitor(w) x)
  rw [show (keys >>= tests) = (keys >>= fun x => tapes >>= fun w => Monitor(w) x) from rfl,
    swap.prEvent_eq (· = true)]
  have games := prEvent_bind_le_add3 tapes (fun w => keys >>= Monitor(w))
    (fun w => Forge(w)) (fun w => Key(w)) (· = true) (· = true) (· = true) 0 (by
      intro w _
      rw [add_zero]
      exact issuer_games base bp2 keys pol sign (pre w) (H w) (suffix w))
  simpa only [add_zero,adv] using games

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
