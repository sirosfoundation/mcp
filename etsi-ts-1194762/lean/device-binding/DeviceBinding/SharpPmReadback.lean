-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmDisplay
import DeviceBinding.PmLastSupport

/-! Every actual release has four cached replies and passes the
typed keyed verifier. Neither branch deletes old entries. -/

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open DatePm
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)
local notation "G" => p.bases.pg
local notation "F" => (prepared p n hash w r)
local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "Y" => Privacy.Observation L N D
local notation "Z" => Record L N D k

local notation "ny" => (nym p pm w)
local notation "Q" => queries p n hash cyclic w r
local notation "jPM" => address p n hash pm w r mask
local notation "out" => packet p n hash pm ny

def Preserved (z : Z) : Prop :=
  ∀ j a, (Sum.elim τ σ : Hash L N D → Option FieldWord) j = some a → cache z j = some a

def Success (x : BLSScalar) (name : BlsG1) (z : Z) : Prop :=
  ∃ o, packet p n hash pm name z = some o ∧ WithPm.Accepted p n hash pm x o ∧
    ∀ i, cache z (key p n hash pm o.1 i) = some (o.2 i)

theorem on_release (x : BLSScalar) (ok : Valid p pm w x) (y : Honest.Result L N D)
    (hy : y ∈ support (readPacket p n hash cyclic w σ r))
    (go : keep p w r.t r.rho = true)
    (b : Last.Result k) (hb : b ∈ support (Last.step pm G S τ M mask))
    (guard : keepMask pm mask = true) :
    Success p n hash pm x ny ((F,y),b) := by
  have a := (Honest.read_support p n hash cyclic w r σ hy).2.2
  rw [ite_eq_left go] at a
  have f := (Last.support_step pm G S τ M mask hb).2.2
  rw [ite_eq_left (show (Pseudonym.representation G (pm.native S) mask).2 ≠ 0 from
    of_decide_eq_true guard)] at f
  obtain ⟨c,hc,proof⟩ := f
  let z : Z := ((F,y),b)
  let H := answerAt z
  let o := present p n hash pm cyclic w r mask H
  have h : H (.inl jPM) = c := by
    change (b.2 jPM).getD 0 = c
    exact congrArg (fun e : Option FieldWord => e.getD 0) hc
  have eq : release ny z = some o.1 := by
    have old := a.2 _ (Honest.total_extends _)
    change (y.1.bind (fun o => b.1.bind (fun u =>
      some (Submission.mk o ny u)))) = _
    rw [old,proof]
    change some (Submission.mk _ ny _) = some (Submission.mk _ ny
      (scalarAnswer (H (.inl jPM)),Pseudonym.responseShift (scalarAnswer (H (.inl jPM))) M mask))
    rw [h]
    rfl
  have keys : H ∘ key p n hash pm o.1 = o.2 := funext
    (readback p n hash pm cyclic w r mask H ok)
  refine ⟨o,?_,accepted p n hash pm cyclic w r mask H ok go guard,?_⟩
  · change Option.map (fun v => (v,H ∘ key p n hash pm v)) (release ny z) = some o
    rw [eq,Option.map_some,keys]
  · intro i
    have presentKey : ∃ d, cache z (key p n hash pm o.1 i) = some d := by
      cases i using Fin.cases with
      | zero =>
        change ∃ d, b.2 (pm.payload S ((pm.fs G).firstMsg S (o.1.proof))) = some d
        rw [show (pm.fs G).firstMsg S (o.1.proof) =
          Pseudonym.representation G (pm.native S) mask from
          Pseudonym.recompute_honest G (pm.native S) M mask
            (witness p n hash pm w r ok) (scalarAnswer (H (.inl jPM)))]
        exact ⟨c,hc⟩
      | succ j =>
        have K : Replay.key p n hash o.1.packet = Q := by
          have l : Replay.key p n hash o.1.packet = readQueries p n hash o.1.packet := by
            funext t
            fin_cases t <;> rfl
          exact l.trans (Honest.readback p n hash cyclic w r _ _ _)
        change ∃ d, y.2 (Replay.key p n hash o.1.packet j) = some d
        rw [K]
        exact a.1 j
    obtain ⟨d,hd⟩ := presentKey
    rw [← congrFun keys i]
    change cache z _ = some ((cache z _).getD 0)
    rw [hd]
    rfl

end DeviceBinding.SharpVec.WithPm.Show
