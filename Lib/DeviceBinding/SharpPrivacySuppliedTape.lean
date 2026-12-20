-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyGuesses

/-! On a fixed honest tape there is exactly one right triple of labels.
These labels do not depend on the sampled replies. A genuine stop
selects only the all-fresh triple. In either case the same screening
factor applies, so there is no selective conditioning on release. -/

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

variable (w : Credential) (r : Honest.Draw d)

local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "K" => Honest.keep p w r.t r.rho
local notation "F" => front p d n hash (walletPoints p n w r.t r.rho)

def required : Labels :=
  if K then lookup start Q else Alphabet.empty

local notation "LabelsAt" => required p d n hash cyclic start w r

theorem covered (cover : Covers start book) : Alphabet.valid book LabelsAt := by
  unfold required
  split
  · exact Alphabet.valid_mk book _ _ _ (cover _) (cover _) (cover _)
  · exact Alphabet.valid_mk book _ _ _ (by simp) (by simp) (by simp)

variable [DecidableEq Address]

def outcome (u : Words) : Full :=
  if K then reported (F,install p d n hash start (supplied p d n hash cyclic w r u))
  else reported (F,none,start)

local notation "Out" => outcome p d n hash cyclic start w r
local notation "Check" => checked p d n hash cyclic start w
local notation "Read" => Honest.readPacket p d n hash cyclic w start r

theorem matching (g : Labels × Words) :
    Check g r = if g.1 = LabelsAt then some (Out g.2) else none := by
  by_cases pass : K = true
  · simp only [checked,required,outcome,pass,ite_true,finish,supplied,keys_answer]
    rfl
  · simp only [checked,required,outcome,ite_eq_right pass,stopped]

theorem fixed_tape (cover : Covers start book) :
    (do let g ← Alphabet.guesses book; pure (Check g r)) =ᵈ
      (Read >>= fun y => Alphabet.priced book (reported (F,y))) := by
  simp only [matching]
  refine (Alphabet.triple book LabelsAt (covered p d n hash cyclic start book w r cover) Out).trans ?_
  by_cases pass : K = true
  · rw [FixedPrior.three_reads p d n hash cyclic w r start pass]
    simp only [required,outcome,pass,ite_true,lookup,Alphabet.supply,bind_assoc,pure_bind]
    exact EvalDistEq.rfl
  · simp only [Honest.readPacket,ite_eq_right pass,pure_bind,outcome]
    exact EvalDistEq.bind_const _ _

end Supplied

end DeviceBinding.SharpDate.Privacy
