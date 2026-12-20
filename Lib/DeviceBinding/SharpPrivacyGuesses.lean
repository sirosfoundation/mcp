-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyWords
import DeviceBinding.SharpPrivacyAlphabet

/-! Given any triple of fresh or stored reply labels, simulate on
the selected full words and compare the labels with actual old cells.
Do not install cells after a mismatch. A genuine wallet stop is
retained precisely on the triple of fresh labels. -/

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

def Covers : Prop := ∀ j v, start j = some v → v ∈ book

def lookup (q : Fin 3 → Address) : Labels := (start (q 0),start (q 1),start (q 2))

def stopped (labels : Labels) (v : Points) : Option Full :=
  if labels = Alphabet.empty then some (reported (front p d n hash v,none,start)) else none

variable [DecidableEq Address]

def finish (labels : Labels) (t : Extended) : Option Full :=
  if labels = lookup start (keys p d n hash t.packet) then
    some (reported (front p d n hash t.packet.points,install p d n hash start t))
  else none

def given (g : Labels × Words) (v : Points) : ProbComp (Option Full) :=
  if enabled v then finish p d n hash start g.1 <$>
    localSim d p n hash cyclic v g.2.1 g.2.2.1 g.2.2.2
  else pure (stopped p d n hash start g.1 v)

variable (w : Credential) (rho shift : BLSScalar) (r₁ r₂ : BLSScalarˣ)
    (g : Labels × Words)

def supplied (r : Honest.Draw d) (u : Words) : Extended :=
  ⟨Honest.answer p d n hash cyclic w r u.1 u.2.1 u.2.2,u.1,u.2.1,u.2.2⟩

def checked (r : Honest.Draw d) : Option Full :=
  if Honest.keep p w r.t r.rho then
    finish p d n hash start g.1 (supplied p d n hash cyclic w r g.2)
  else stopped p d n hash start g.1 (walletPoints p n w r.t r.rho)

local notation "Check" => checked p d n hash cyclic start w g
local notation "V" => walletPoints p n w (blank shift r₁ r₂) rho

theorem prepared (lo : d.lo ≤ w.value.val) (hi : w.value.val ≤ d.hi) :
    (do
      let mask ← $ᵗ Mask
      let h ← $ᵗ BLSScalar
      let tape ← $ᵗ Tape d
      pure (Check ⟨⟨r₁,r₂,shift,mask,h⟩,rho,tape⟩)) =ᵈ
      given p d n hash cyclic start g V := by
  unfold given
  split
  next pass =>
    refine EvalDistEq.trans ?_ ((local_law d p n hash cyclic w rho
      (blank shift r₁ r₂) lo hi g.2.1 g.2.2.1 g.2.2.2).map (finish p d n hash start g.1))
    simp only [atWords,map_bind,map_pure]
    refine EvalDistEq.bind_right _ fun mask => ?_
    refine EvalDistEq.bind_right _ fun h => ?_
    refine EvalDistEq.bind_right _ fun tape => ?_
    have go : Honest.keep p w ⟨r₁,r₂,shift,mask,h⟩ rho = true := pass
    simp only [checked,go,ite_true]
    exact EvalDistEq.rfl
  next fail =>
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Mask) _)
    refine EvalDistEq.bind_right _ fun mask => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ BLSScalar) _)
    refine EvalDistEq.bind_right _ fun h => ?_
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Tape d) _)
    refine EvalDistEq.bind_right _ fun tape => ?_
    have stop : ¬Honest.keep p w ⟨r₁,r₂,shift,mask,h⟩ rho = true := fail
    simp only [checked,ite_eq_right stop]
    exact EvalDistEq.rfl

theorem given_law (x : BLSScalar) (ok : Honest.Ready p d w x) :
    Check <$> Honest.draws d =ᵈ (samplePoints p >>= given p d n hash cyclic start g) := by
  refine EvalDistEq.trans ?_ (points_law p n w cyclic ok.issued (given p d n hash cyclic start g))
  simp only [Honest.draws,map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun a => ?_
  refine EvalDistEq.bind_right _ fun b => ?_
  refine EvalDistEq.bind_right _ fun u => ?_
  refine EvalDistEq.bind_right _ fun v => ?_
  exact prepared p d n hash cyclic start w a b u v g ok.lower ok.upper

end Supplied

end DeviceBinding.SharpDate.Privacy
