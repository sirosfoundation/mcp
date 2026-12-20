-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecAttempts
import DeviceBinding.SharpPrivacyRetries

/-! Identification of a public trial with the full honest observation
at a constant acceptance probability. For each fixed draw the three
query addresses precede all three replies, and there is exactly one
eligible triple of labels, including on an aborted presentation. -/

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
    (w : Honest.Credential L) (r : Honest.Draw p)

local notation "Q" => Honest.queries p n hash cyclic w r
local notation "K" => Honest.keep p w r.t r.rho
local notation "F" => Honest.prepared p n hash w r

def required : Labels :=
  if K then lookup start Q else SharpDate.Privacy.Alphabet.empty

local notation "LabelsAt" => required p n hash cyclic start w r

theorem covered (cover : Covers start book) : SharpDate.Privacy.Alphabet.valid book LabelsAt := by
  unfold required
  split
  · exact SharpDate.Privacy.Alphabet.valid_mk book _ _ _ (cover _) (cover _) (cover _)
  · exact SharpDate.Privacy.Alphabet.valid_mk book _ _ _ (by simp) (by simp) (by simp)

variable [DecidableEq (Address L N D)]

def outcome (u : Words) : Full L N D :=
  if K then reported (F,install p n hash start (supplied p n hash cyclic w r u))
  else reported (F,none,start)

local notation "Out" => outcome p n hash cyclic start w r
local notation "Check" => checked p n hash cyclic start w
local notation "Read" => Honest.readPacket p n hash cyclic w start r

theorem matching (g : Labels × Words) :
    Check g r = if g.1 = LabelsAt then some (Out g.2) else none := by
  by_cases pass : K = true
  · simp only [checked,required,outcome,pass,ite_true,finish,supplied,Honest.readback]
    rfl
  · simp only [checked,required,outcome,ite_eq_right pass,stopped]
    rfl

theorem fixed_tape (cover : SharpDate.Privacy.Alphabet.valid book LabelsAt) :
    (do let g ← SharpDate.Privacy.Alphabet.guesses book; pure (Check g r)) =ᵈ
      (Read >>= fun y => SharpDate.Privacy.Alphabet.priced book (reported (F,y))) := by
  simp only [matching]
  refine (SharpDate.Privacy.Alphabet.triple book LabelsAt cover Out).trans ?_
  by_cases pass : K = true
  · rw [three_reads p n hash cyclic w r start pass]
    simp only [required,outcome,pass,ite_true,lookup,SharpDate.Privacy.Alphabet.supply,bind_assoc,pure_bind]
    exact EvalDistEq.rfl
  · simp only [Honest.readPacket,ite_eq_right pass,pure_bind,outcome]
    exact EvalDistEq.bind_const _ _

variable (x : BLSScalar)

local notation "Try" => attempt p n hash cyclic start book (revealed p w)
local notation "Real" => observed p n hash cyclic w x start

theorem priced_law (ok : Honest.Ready p w x)
    (valid : ∀ t, SharpDate.Privacy.Alphabet.valid book (required p n hash cyclic start w t)) :
    Try =ᵈ (Real >>= SharpDate.Privacy.Alphabet.priced book) := by
  let g := SharpDate.Privacy.Alphabet.guesses book
  let draw := Honest.draws p
  let f := checked p n hash cyclic start w
  have E : Try =ᵈ (g >>= fun choice => f choice <$> draw) :=
    EvalDistEq.bind_right _ fun choice =>
      (given_law p n hash cyclic start w choice x ok).symm
  have swap := EvalDistEq.bind_bind_swap g draw (fun choice t => pure (f choice t))
  simp only [← map_eq_pure_bind] at swap
  refine E.trans ?_
  simp only [map_eq_bind_pure_comp] at swap ⊢
  refine swap.trans ?_
  rw [report_law p n hash cyclic w x start ok,bind_map_left]
  simp only [withFront,bind_assoc,pure_bind]
  exact EvalDistEq.bind_right _ fun t => fixed_tape p n hash cyclic start book w t (valid t)

theorem attempt_exact (ok : Honest.Ready p w x) (cover : Covers start book) :
    SharpDate.Privacy.Alphabet.Exact book Try Real := by
  intro E miss
  have law := priced_law p n hash cyclic start book w x ok
    (fun t => covered p n hash cyclic start book w t cover)
  exact (law.prEvent_eq E).trans (SharpDate.Privacy.Alphabet.selected book Real E miss)

end DeviceBinding.SharpVec.Privacy
