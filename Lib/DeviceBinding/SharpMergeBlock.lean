-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergeBoth

/-! Fix the commitments and prefix coins. Drawing an unused independent PM mask in this distribution identity leaves an early stop unchanged. The actual program still skips the suffix on refusal. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (i : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p)
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)

local notation "F" => prepared p i hash w r
local notation "Q" => queries p i hash cyclic w r
local notation "G" => p.bases.pg
local notation "S" => statement p i hash pm w r
local notation "W" => openings p pm w r
local notation "E" => (fun _ : Address L N D => (none : Option FieldWord))
local notation "U" => (fun _ : ByteArray => (none : Option FieldWord))

noncomputable def block : ProbComp (Show.Record L N D k) := do
  let y ← readPacket p i hash cyclic w σ r
  let z ← Last.real pm G S τ W
  pure (combine τ F y z)

theorem displayLaw :
    display p i hash pm cyclic w σ τ =ᵈ
      (draws p >>= fun d => block p i hash pm cyclic w d σ τ) := by
  refine EvalDistEq.bind_right _ fun d => EvalDistEq.bind_right _ fun y => ?_
  unfold Show.next
  split
  next ok =>
    simp only [combine,ok,ite_true,map_eq_bind_pure_comp,Function.comp_def]
    exact EvalDistEq.rfl
  next stop =>
    simp only [combine,ite_eq_right stop]
    exact (EvalDistEq.bind_const _ _).symm

theorem blockLaw (x : BLSScalar) (ok : Valid p pm w x)
    (early : ∀ j, σ (Q j) = none) (late : ∀ b, τ (pm.payload S b) = none) :
    block p i hash pm cyclic w r σ τ =
      restore p i hash pm σ τ (nym p pm w) <$> block p i hash pm cyclic w r E U := by
  unfold block
  rw [← prefixLaw p i hash cyclic w r σ early,
    ← lastLaw pm G S τ W (witness p i hash pm w r ok) late]
  simp only [bind_map_left,map_bind,map_pure,restore_combine]
  rfl

end DeviceBinding.SharpVec.WithPm.OnePass
