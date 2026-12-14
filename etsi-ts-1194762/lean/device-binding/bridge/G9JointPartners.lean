-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointRetabling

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

variable {A : Type} {B : A → Type}

/-- Reinsert the actual saved issuer record and its trace, without changing
the replacement digest or the observed post-nonce bytes. -/
def retain (z : Saved B) (r : BindingDigest × B z.1) : BindingDigest × Saved B :=
  (r.1, ⟨z.1,z.2.1,r.2⟩)

variable (pre : OracleComp RawSHA A) (post : (x : A) → OracleComp RawSHA (B x))
variable (msg : (x : A) → B x → Fin 3 → ByteArray) (dev : (x : A) → B x → DeviceFrame)
  (score : (x : A) → B x → Bool) (cfg : DeviceConfig)
variable {b m : ℕ} (C : Cover b) (number : Coordinate b ≃ Fin m) (outside : PublicSHA)

local notation "P" => both pre post
local notation "MM" => (fun z : Saved B => msg (Sigma.fst z) (Prod.snd (Sigma.snd z)))
local notation "DD" => selected P (fun z : Saved B => dev (Sigma.fst z) (Prod.snd (Sigma.snd z)))
local notation "SS" => (fun z : Saved B => score (Sigma.fst z) (Prod.snd (Sigma.snd z)))

/-- A successful joint search outside the prior trace gives partners for
one fixed continuation. These are precisely the four returned responses. -/
theorem saved_partners (z : Response m (Saved B))
    (fresh : NoPrior (PublicFour.sha C number outside z.1.1) MM DD z.1.2.1)
    (partners : Partners C number outside MM DD P SS cfg z) :
    let a := z.1.2.1
    ∃ rs : PublicRounds.Siblings 4 BindingDigest (B a.1),
      z.1.2.2 = some (fun i => retain a (rs i)) ∧
      Partners C number outside (msg a.1) (dev a.1) (post a.1) (score a.1) cfg
        ((z.1.1,a.2.2,some rs),z.2) := by
  intro a
  let H := PublicFour.sha C number outside z.1.1
  obtain ⟨got,rs,found,scalar,device⟩ := partners
  change a = run P H at got
  have observed : a.2.2 = run (post a.1) H := by rw [got,both_exact]
  have at_run (y : Saved B) (T : PublicSHA) (eq : y = run P T) :
      DD y = dev y.1 y.2.2 := by rw [eq,selected_run]
  let next := fun i : Fin 4 => Function.update H (pivot H MM DD a i) (rs i).1
  let stripped := fun i : Fin 4 => ((rs i).1, run (post a.1) (next i))
  have raw (i : Fin 4) : (rs i).2 = run P (next i) := by
    cases i using Fin.lastCases with
    | last =>
      change (rs 3).2 = run P (Function.update H (pivot H MM DD a 3) (rs 3).1)
      rw [device_pivot]
      exact device.1
    | cast j =>
      unfold next
      rw [scalar_pivot]
      exact (scalar j).1
  have same (i : Fin 4) : (rs i).2 = (retain a (stripped i)).2 :=
    (raw i).trans (resume_at pre post H a got (pivot H MM DD a i) (rs i).1 (fresh i)).2.2
  refine ⟨stripped,found.trans (congrArg some (funext fun i => Prod.ext rfl (same i))),
    observed,stripped,rfl,?_,?_⟩
  · intro j
    obtain ⟨_,accepted,sameMsg,cmp⟩ := scalar j
    rw [same j.castSucc] at accepted sameMsg cmp
    exact ⟨congrArg (run (post a.1)) (scalar_pivot H MM DD a (rs j.castSucc).1 j),
      accepted,sameMsg,cmp⟩
  · obtain ⟨_,accepted,sameKey,cmp⟩ := device
    have old := at_run a H got
    have sibling := at_run _ _ (raw (Fin.last 3))
    change DD a = dev a.1 a.2.2 at old
    change (DD (rs (Fin.last 3)).2).key = (DD a).key at sameKey
    rw [sibling] at sameKey cmp
    rw [same (Fin.last 3)] at accepted sameKey cmp
    have step : next 3 = substitute H (dev a.1 a.2.2).key (rs 3).1 := by
      unfold next
      rw [device_pivot,old]
    refine ⟨?_,accepted,?_,?_⟩
    · exact congrArg (run (post a.1)) step
    · exact sameKey.trans (congrArg DeviceFrame.key old)
    · rw [← old]
      exact cmp

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
