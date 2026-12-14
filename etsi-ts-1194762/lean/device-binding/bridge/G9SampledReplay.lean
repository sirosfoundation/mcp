-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9SampledExperiments
import G9JointSearchCongr
import G9JointCertificateBound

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

def blank (v : Sigma B) : Saved B := ⟨v.1,[],v.2⟩

def erase (z : Response m (Saved B)) : Response m (Saved B) :=
  ((z.1.1,blank (withoutTrace z.1.2.1),
    (z.1.2.2.map (PublicRounds.projectSiblings withoutTrace)).map
      (PublicRounds.projectSiblings blank)),z.2)

local notation "Payload" => (payload ∘ withoutTrace)
local notation "Frame" => (frame ∘ withoutTrace)
local notation "Device" => selected (both init post) Frame
local notation "Score" => (accept ∘ withoutTrace)
local notation "Index" => publicIndex C number outside payload frame
local notation "Replay(" x ")" => publicPost post C number outside x
local notation "H(" c ")" => PublicFour.sha C number outside c

/-- Only caller state and the public table are available in phase two.
Blank auxiliary logs are discarded by the public output projection. -/
def resumePublic (c : Words m) (x : A) : ProbComp (Response m (Saved B)) :=
  (fun r => ((c,blank (Replay(x) c),r.1.map (PublicRounds.projectSiblings blank)),r.2)) <$>
    PublicRounds.afterRun Replay(x) (fun _ => accept) Index (fun _ a _ => accept a) c


local notation "Full" => (fun c : Words m => run (both init post) H(c))

local notation "Public(" c ")" => resumePublic post C number outside payload frame accept c (run init H(c))

theorem resume_le (s : Selection C outside Device) (Q : Response m (Saved B) → Prop) :
    Pr{let z ← PublicFour.joint C number outside Payload Device s (both init post) Score}[NoPrior H(z.1.1) Payload Device z.1.2.1 ∧ Q (erase z)] ≤
    Pr{let z ← (($ᵗ (Words m) : ProbComp _) >>= fun c => Public(c))}[Q z] := by
  have law : run (simulateQ (route C number outside) (both init post)) = Full :=
    funext (exactRun C number (both init post) outside)
  unfold PublicFour.joint PublicRounds.search PublicRounds.attempt
  rw [law]
  apply prEvent_bind_mono_of_forall_le
  intro c
  rw [prEvent_map]
  by_cases ok : NoPrior H(c) Payload Device (Full c)
  · have eq := afterRun_public init post C number outside payload frame accept s c ok
    have left : (run (both init post) H(c)).1 = run init H(c) := congrArg Sigma.fst (both_exact init post H(c))
    have same : withoutTrace (Full c) = Replay(run init H(c)) c := by
      dsimp only [withoutTrace]
      rw [both_exact]
      rfl
    dsimp only at eq
    unfold resumePublic
    rw [← left, ← eq, prEvent_map, prEvent_map]
    apply prEvent_mono
    intro z hz
    dsimp only [erase] at hz
    rw [same,← left] at hz
    exact hz.2
  · simp only [ok, false_and,prEvent_false,zero_le]

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
