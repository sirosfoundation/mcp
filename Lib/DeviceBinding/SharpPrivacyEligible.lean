-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacySupplied

/-! The public book only needs old answers at possible queries of this
request. The condition quantifies over *all* credentials and draws and
does not depend on the holder. Neither the cache nor the attempt changes.
The only use of eligibility is at the fixed-draw counting step. -/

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


def Eligible : Prop := ∀ w r, Alphabet.valid book (required p d n hash cyclic start w r)

theorem eligible_of_covers (cover : Covers start book) :
    Eligible p d n hash cyclic start book :=
  fun w r => covered p d n hash cyclic start book w r cover

namespace Scoped

variable (w : Credential) (r : Honest.Draw d)

local notation "K" => Honest.keep p w r.t r.rho
local notation "F" => front p d n hash (walletPoints p n w r.t r.rho)
local notation "LabelsAt" => required p d n hash cyclic start w r

variable [DecidableEq Address]

local notation "Out" => outcome p d n hash cyclic start w r
local notation "Check" => checked p d n hash cyclic start w
local notation "Read" => Honest.readPacket p d n hash cyclic w start r

theorem fixed_tape (cover : Eligible p d n hash cyclic start book) :
    (do let g ← Alphabet.guesses book; pure (Check g r)) =ᵈ
      (Read >>= fun y => Alphabet.priced book (reported (F,y))) := by
  simp only [matching]
  refine (Alphabet.triple book LabelsAt (cover w r) Out).trans ?_
  by_cases pass : K = true
  · rw [FixedPrior.three_reads p d n hash cyclic w r start pass]
    simp only [required,outcome,pass,ite_true,lookup,Alphabet.supply,bind_assoc,pure_bind]
    exact EvalDistEq.rfl
  · simp only [Honest.readPacket,ite_eq_right pass,pure_bind,outcome]
    exact EvalDistEq.bind_const _ _

variable (x : BLSScalar)

local notation "Try" => attempt p d n hash cyclic start book
local notation "Real" => observed p d n hash cyclic w x start

theorem priced_law (ok : Honest.Ready p d w x) (cover : Eligible p d n hash cyclic start book) :
    Try =ᵈ (Real >>= Alphabet.priced book) := by
  let g := Alphabet.guesses book
  let draw := Honest.draws d
  let f := checked p d n hash cyclic start w
  have E : Try =ᵈ (g >>= fun choice => f choice <$> draw) :=
    EvalDistEq.bind_right _ fun choice =>
      (given_law p d n hash cyclic start w choice x ok).symm
  have swap := EvalDistEq.bind_bind_swap g draw (fun choice r => pure (f choice r))
  simp only [← map_eq_pure_bind] at swap
  refine E.trans ?_
  simp only [map_eq_bind_pure_comp] at swap ⊢
  refine swap.trans ?_
  rw [observed,report_law p d n hash cyclic w x start ok,bind_map_left]
  simp only [withFront,bind_assoc,pure_bind]
  exact EvalDistEq.bind_right _ fun r => fixed_tape p d n hash cyclic start book w r cover

theorem event (ok : Honest.Ready p d w x) (cover : Eligible p d n hash cyclic start book)
    (E : Option Full → Prop) (miss : ¬ E none) :
    Pr{let z ← Try}[E z] = Alphabet.price book * Pr{let z ← Real}[E (some z)] :=
  ((priced_law p d n hash cyclic start book w x ok cover).prEvent_eq E).trans
    (Alphabet.selected book Real E miss)

theorem acceptance (ok : Honest.Ready p d w x) (cover : Eligible p d n hash cyclic start book) :
    Pr{let z ← Try}[z ≠ none] = Alphabet.price book := by
  rw [event p d n hash cyclic start book w x ok cover (fun z => z ≠ none) (fun h => h rfl)]
  simp

end Scoped
end Supplied

end DeviceBinding.SharpDate.Privacy
