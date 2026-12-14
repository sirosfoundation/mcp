-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledFresh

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

variable {A : Type} {B : A → Type} {r m : ℕ}
    (init : OracleComp RawSHA A) (post : (x : A) → OracleComp RawSHA (B x))
    (C : Cover r) (number : Coordinate r ≃ Fin m) (outside : PublicSHA)
    (payload : Sigma B → Fin 3 → ByteArray) (frame : Sigma B → DeviceFrame)
    (accept : Sigma B → Bool)

local notation "Payload" => (payload ∘ withoutTrace)
local notation "Frame" => (frame ∘ withoutTrace)
local notation "Device" => selected (both init post) Frame
local notation "Score" => (accept ∘ withoutTrace)
local notation "Index" => publicIndex C number outside payload frame
local notation "Replay(" x ")" => publicPost post C number outside x
local notation "H(" c ")" => PublicFour.sha C number outside c


variable (read : Response m (Saved B) → Guess L) (event : A → Guess L → Prop)
theorem projected_event (sel : Selection C outside Device)
    (erased : ∀ z, read (erase z) = read z) :
    Pr{let z ← PublicFour.joint C number outside Payload Device sel (both init post) Score}[NoPrior H(z.1.1) Payload Device z.1.2.1 ∧ event z.1.2.1.1 (read z)] ≤
    Pr{let v ← (($ᵗ (Words m) : ProbComp _) >>= fun c =>
      let a := run init H(c)
      (fun z => decide (event a z)) <$> (read <$>
        resumePublic post C number outside payload frame accept c a))}[v = true] := by
  let Q := fun z : Response m (Saved B) => event z.1.2.1.1 (read z)
  have reduce := resume_le init post C number outside payload frame accept sel Q
  have eq (z : Response m (Saved B)) : Q (erase z) = Q z := by
    unfold Q
    rw [erased]
    rfl
  simp only [eq] at reduce
  refine reduce.trans ?_
  apply prEvent_bind_mono_of_forall_le
  intro c
  simp only [resumePublic,prEvent_map,decide_eq_true_eq]
  exact le_rfl

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
