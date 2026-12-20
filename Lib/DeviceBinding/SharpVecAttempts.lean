-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecObservation
import DeviceBinding.SharpPrivacyAlphabet

/-! A public trial on an arbitrary fixed prior. Each guess specifies a
possible old word or a fresh read at each tag. A mismatch emits only
the outer marker, never a modified cache. A pre-read stop is retained
on the all-fresh guess and contains the actual public preparation. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec OracleComp OracleSpec
open SharpDate.Privacy.Alphabet (Labels Words)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (start : Honest.Table L N D) (book : Finset FieldWord)

def Covers : Prop := ∀ j v, start j = some v → v ∈ book

def lookup (q : Fin 3 → Address L N D) : Labels := (start (q 0),start (q 1),start (q 2))

def stopped (seen : Fin D → BLSScalar) (labels : Labels) (v : Points BlsG1 N) :
    Option (Full L N D) :=
  if labels = SharpDate.Privacy.Alphabet.empty then some (reported (front p n hash v seen,none,start)) else none

variable [DecidableEq (Address L N D)]

def finish (labels : Labels) (t : Extended L N D) : Option (Full L N D) :=
  if labels = lookup start (Honest.readQueries p n hash t.packet) then
    some (reported (front p n hash t.packet.points t.packet.disclosed,install p n hash start t))
  else none

def given (seen : Fin D → BLSScalar) (g : Labels × Words) (v : Points BlsG1 N) :
    ProbComp (Option (Full L N D)) :=
  if enabled v then finish p n hash start g.1 <$>
    localSim p n hash cyclic seen v g.2.1 g.2.2.1 g.2.2.2
  else pure (stopped p n hash start seen g.1 v)

noncomputable def attempt (seen : Fin D → BLSScalar) : ProbComp (Option (Full L N D)) := do
  let g ← SharpDate.Privacy.Alphabet.guesses book
  samplePoints p.bases p.issuer N >>= given p n hash cyclic start seen g

variable (w : Honest.Credential L) (rho : Fin N → BLSScalar) (shift : BLSScalar)
    (r₁ r₂ : BLSScalarˣ) (g : Labels × Words)

def supplied (r : Honest.Draw p) (u : Words) : Extended L N D :=
  ⟨Honest.answer p n hash cyclic w r u.1 u.2.1 u.2.2,u.1,u.2.1,u.2.2⟩

def checked (r : Honest.Draw p) : Option (Full L N D) :=
  if Honest.keep p w r.t r.rho then
    finish p n hash start g.1 (supplied p n hash cyclic w r g.2)
  else stopped p n hash start (revealed p w) g.1
    (Honest.walletPoints p.bases p.layout w r.t r.rho)

local notation "Check" => checked p n hash cyclic start w g
local notation "V" => Honest.walletPoints p.bases p.layout w (blank shift r₁ r₂) rho

theorem prepared (lo : p.date.lo ≤ (Honest.selected p w.value).val)
    (hi : (Honest.selected p w.value).val ≤ p.date.hi) :
    Check <$> masks p rho shift r₁ r₂ =ᵈ given p n hash cyclic start (revealed p w) g V := by
  unfold given
  split
  next pass =>
    refine EvalDistEq.trans ?_ ((local_law p n hash cyclic w rho
      (blank shift r₁ r₂) lo hi g.2.1 g.2.2.1 g.2.2.2).map (finish p n hash start g.1))
    simp only [atWords,masks,map_bind,map_pure]
    refine EvalDistEq.bind_right _ fun mask => EvalDistEq.bind_right _ fun h =>
      EvalDistEq.bind_right _ fun tape => ?_
    have go : Honest.keep p w ⟨r₁,r₂,shift,mask,h⟩ rho = true := pass
    simp only [checked,go,ite_true]
    exact EvalDistEq.rfl
  next fail =>
    refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (masks p rho shift r₁ r₂) _)
    simp only [masks,map_bind,map_pure,bind_assoc,pure_bind]
    refine EvalDistEq.bind_right _ fun mask => EvalDistEq.bind_right _ fun h =>
      EvalDistEq.bind_right _ fun tape => ?_
    have stop : ¬Honest.keep p w ⟨r₁,r₂,shift,mask,h⟩ rho = true := fail
    simp only [checked,ite_eq_right stop]
    exact EvalDistEq.rfl

theorem given_law (x : BLSScalar) (ok : Honest.Ready p w x) :
    Check <$> Honest.draws p =ᵈ (samplePoints p.bases p.issuer N >>=
      given p n hash cyclic start (revealed p w) g) := by
  refine EvalDistEq.trans ?_ (points_law p w x cyclic ok.setup.key ok.setup.issuerBase
    ok.issued (given p n hash cyclic start (revealed p w) g))
  simp only [Honest.draws,map_bind,map_pure]
  refine EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b =>
    EvalDistEq.bind_right _ fun u => EvalDistEq.bind_right _ fun v => ?_
  have h := prepared p n hash cyclic start w a b u v g ok.lower ok.upper
  simp only [masks,map_bind,map_pure] at h
  exact h

end DeviceBinding.SharpVec.Privacy
