-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyEligible

/-! A fixed public point tuple. On the honest side keep the blinding,
shift and both nonzero multipliers fixed while drawing all three
remaining masks afresh. A cover is required only at this commitment
and works uniformly over the private state. -/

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

def Fits (j : BlsG1) : Prop :=
  ∀ (w : Credential) (r : Honest.Draw d), (walletPoints p n w r.t r.rho).commitment = j →
    Alphabet.valid book (required p d n hash cyclic start w r)

variable [DecidableEq Address]

/-- Mask and word draws, before shortcutting a disabled preparation. -/
noncomputable def proposed (v : Points) : ProbComp (Option Full) := do
  let g ← Alphabet.guesses book
  given p d n hash cyclic start g v

variable (w : Credential) (r : Honest.Draw d)

local notation "K" => Honest.keep p w r.t r.rho
local notation "F" => front p d n hash (walletPoints p n w r.t r.rho)
local notation "LabelsAt" => required p d n hash cyclic start w r
local notation "Out" => outcome p d n hash cyclic start w r
local notation "Check" => checked p d n hash cyclic start w
local notation "Read" => Honest.readPacket p d n hash cyclic w start r

theorem at_tape (cover : Alphabet.valid book LabelsAt) :
    (do let g ← Alphabet.guesses book; pure (Check g r)) =ᵈ
      (Read >>= fun y => Alphabet.priced book (reported (F,y))) := by
  simp only [matching]
  refine (Alphabet.triple book LabelsAt cover Out).trans ?_
  by_cases pass : K = true
  · rw [FixedPrior.three_reads p d n hash cyclic w r start pass]
    simp only [required,outcome,pass,ite_true,lookup,Alphabet.supply,bind_assoc,pure_bind]
    exact EvalDistEq.rfl
  · simp only [Honest.readPacket,ite_eq_right pass,pure_bind,outcome]
    exact EvalDistEq.bind_const _ _

variable (rho shift : BLSScalar) (r₁ r₂ : BLSScalarˣ)

def remaining : ProbComp (Honest.Draw d) := do
  let mask ← $ᵗ Mask
  let h ← $ᵗ BLSScalar
  let tape ← $ᵗ Tape d
  pure ⟨⟨r₁,r₂,shift,mask,h⟩,rho,tape⟩

local notation "V" => walletPoints p n w (blank shift r₁ r₂) rho
local notation "Draw" => remaining d rho shift r₁ r₂

def read : ProbComp Full := do
  let t ← Draw
  let y ← Honest.readPacket p d n hash cyclic w start t
  pure (reported (front p d n hash V,y))

local notation "Real" => read p d n hash cyclic start w rho shift r₁ r₂

theorem price_at_points (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi)
    (cover : Fits p d n hash cyclic start book (V).commitment) :
    proposed p d n hash cyclic start book V =ᵈ (Real >>= Alphabet.priced book) := by
  let g := Alphabet.guesses book
  let f := checked p d n hash cyclic start w
  have E : proposed p d n hash cyclic start book V =ᵈ
      (g >>= fun choice => f choice <$> Draw) := by
    refine EvalDistEq.bind_right _ fun choice => ?_
    simp only [remaining,map_bind,map_pure]
    exact (prepared p d n hash cyclic start w rho shift r₁ r₂ choice lo hi).symm
  have swap := EvalDistEq.bind_bind_swap g Draw (fun choice t => pure (f choice t))
  simp only [← map_eq_pure_bind] at swap
  refine E.trans ?_
  simp only [map_eq_bind_pure_comp] at swap ⊢
  refine swap.trans ?_
  simp only [read,remaining,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun mask => ?_
  refine EvalDistEq.bind_right _ fun h => ?_
  refine EvalDistEq.bind_right _ fun tape => ?_
  let t : Honest.Draw d := ⟨⟨r₁,r₂,shift,mask,h⟩,rho,tape⟩
  exact at_tape p d n hash cyclic start book w t (cover w t rfl)

end Anchored
end Supplied

end DeviceBinding.SharpDate.Privacy
