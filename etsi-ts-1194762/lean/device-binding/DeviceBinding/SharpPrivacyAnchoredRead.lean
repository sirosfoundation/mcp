-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyAnchored
import DeviceBinding.SharpPrivacyRetries

/-! Fix the preparation before the first public guess. Disabled points
release an honest stop immediately, without sampling labels or changing
the cache. For every other input the same public points and prior are
used again after a failed guess. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace Supplied

open Alphabet (Labels Words)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (start : Table) (book : Finset FieldWord)


namespace Anchored

def active (v : Points) : Finset FieldWord :=
  if enabled v then book else ∅

variable [DecidableEq Address]

noncomputable def attempt (v : Points) : ProbComp (Option Full) :=
  if enabled v then proposed p d n hash cyclic start book v
  else pure (some (reported (front p d n hash v,none,start)))

variable (w : Credential) (rho shift : BLSScalar) (r₁ r₂ : BLSScalarˣ)

local notation "V" => walletPoints p n w (blank shift r₁ r₂) rho
local notation "Real" => read p d n hash cyclic start w rho shift r₁ r₂
local notation "Try" => attempt p d n hash cyclic start book V

theorem disabled (off : ¬enabled V = true) :
    Real =ᵈ (pure (reported (front p d n hash V,none,start)) : ProbComp Full) := by
  simp only [read,remaining,bind_assoc,pure_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Mask) _)
  refine EvalDistEq.bind_right _ fun mask => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ BLSScalar) _)
  refine EvalDistEq.bind_right _ fun h => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Tape d) _)
  refine EvalDistEq.bind_right _ fun t => ?_
  unfold Honest.readPacket
  split
  next pass => exact (off pass).elim
  rw [pure_bind]

theorem exact_read (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi)
    (cover : Fits p d n hash cyclic start book (V).commitment) :
    Alphabet.Exact (active book V) Try Real := by
  intro E miss
  by_cases on : enabled V = true
  · rw [active,ite_eq_left on,attempt,ite_eq_left on]
    exact ((price_at_points p d n hash cyclic start book w rho shift r₁ r₂
      lo hi cover).prEvent_eq E).trans (Alphabet.selected book Real E miss)
  · rw [active,ite_eq_right on,attempt,ite_eq_right on,
      (disabled p d n hash cyclic start w rho shift r₁ r₂ on).prEvent_eq]
    simp [Alphabet.price]

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

theorem observed_law (x : BLSScalar) (ok : Honest.Ready p d w x) :
    observed p d n hash cyclic w x start =ᵈ (do
      let a ← $ᵗ BLSScalar
      let b ← $ᵗ BLSScalar
      let u ← $ᵗ BLSScalarˣ
      let v ← $ᵗ BLSScalarˣ
      read p d n hash cyclic start w a b u v) := by
  rw [observed,report_law p d n hash cyclic w x start ok]
  simp only [read,remaining,withFront,Honest.draws,bind_assoc,pure_bind,map_bind,map_pure]
  exact EvalDistEq.rfl

end Anchored
end Supplied

end DeviceBinding.SharpDate.Privacy
