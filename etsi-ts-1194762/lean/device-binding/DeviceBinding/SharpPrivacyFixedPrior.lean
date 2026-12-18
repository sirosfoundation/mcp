-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyFixedReads
import DeviceBinding.SharpPrivacyScreen

/-! Exact two-real privacy on one fixed common prior. Read the
packet and raw words of the empty experiment, compare old words and
thin fresh slots at the same constant rate. This is a proof of
equality of laws. It does not assert efficient conditional sampling
or change the earlier public simulator's contact probability. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace FixedPrior

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)

local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "A" => Honest.answer p d n hash cyclic w r
local notation "K" => Honest.keep p w r.t r.rho
local notation "F" => front p d n hash (walletPoints p n w r.t r.rho)
local notation "Empty" => (fun _ : Address => (none : Option FieldWord))

variable [DecidableEq Address] (start : Table)

/-- A common analysis function on the empty observation. On any
retained output the installation agrees with all occupied old cells.
An actual pre-read rejection remains visible with unchanged cache. -/
noncomputable def transfer (z : Observation) : ProbComp (Option Observation) :=
  match z.2.1 with
  | none => Screen.priced (z.1,none,start)
  | some o =>
    let q := keys p d n hash o
    let t := decode p d n hash o z.2.2
    Screen.screen (start (q 0)) (start (q 1)) (start (q 2))
      t.holderWord t.validityWord t.dateWord (z.1,install p d n hash start t)

local notation "Reweight" => transfer p d n hash start

theorem on_install (a b c : FieldWord) :
    Reweight (F,install p d n hash Empty ⟨A a b c,a,b,c⟩) =
      Screen.screen (start (Q 0)) (start (Q 1)) (start (Q 2)) a b c
        (F,install p d n hash start ⟨A a b c,a,b,c⟩) := by
  let o := A a b c
  let q := keys p d n hash o
  let t := decode p d n hash o (install p d n hash Empty ⟨o,a,b,c⟩).2
  have E : t = ⟨o,a,b,c⟩ := readback p d n hash cyclic w r Empty a b c
  have H : q = Q := keys_answer p d n hash cyclic w r a b c
  change Screen.screen (start (q 0)) (start (q 1)) (start (q 2))
    t.holderWord t.validityWord t.dateWord (F,install p d n hash start t) = _
  rw [E,H]

theorem fixed_tape :
    (Honest.readPacket p d n hash cyclic w Empty r >>= fun y => Reweight (F,y)) =ᵈ
      (Honest.readPacket p d n hash cyclic w start r >>= fun y => Screen.priced (F,y)) := by
  by_cases pass : K = true
  · rw [read_install p d n hash cyclic w r Empty (fun _ => rfl) pass,
      three_reads p d n hash cyclic w r start pass]
    simp only [bind_assoc,pure_bind,on_install]
    exact Screen.triple (start (Q 0)) (start (Q 1)) (start (Q 2))
      (fun a b c => (F,install p d n hash start ⟨A a b c,a,b,c⟩))
  · simp only [Honest.readPacket,ite_eq_right pass,pure_bind]
    exact EvalDistEq.rfl

theorem law :
    (withFront p d n hash cyclic w Empty >>= Reweight) =ᵈ
      (withFront p d n hash cyclic w start >>= Screen.priced) := by
  simp only [withFront,bind_assoc,pure_bind]
  exact EvalDistEq.bind_right _ fun t => fixed_tape p d n hash cyclic w t start

variable (other : Credential) (x : BLSScalar)

/-- Every fixed prior is allowed, including three occupied cells.
The comparison retains preparation even on an identity rejection. -/
theorem front_two (ok : Honest.Ready p d w x) (ok' : Honest.Ready p d other x) :
    withFront p d n hash cyclic w start =ᵈ withFront p d n hash cyclic other start := by
  have E := (withFront_law p d n hash cyclic w Empty ok.issued ok.lower ok.upper
    (empty_clear p d n hash cyclic w)).trans
    (withFront_law p d n hash cyclic other Empty ok'.issued ok'.lower ok'.upper
      (empty_clear p d n hash cyclic other)).symm
  apply Screen.cancel
  exact (law p d n hash cyclic w start).symm.trans
    ((E.bind_left Reweight).trans (law p d n hash cyclic other start))

theorem full_two (ok : Honest.Ready p d w x) (ok' : Honest.Ready p d other x) :
    observed p d n hash cyclic w x start =ᵈ observed p d n hash cyclic other x start :=
  (front_two p d n hash cyclic w start other x ok ok').map (scored p d n hash x)

theorem wallet_two (ok : Honest.Ready p d w x) (ok' : Honest.Ready p d other x) :
    Honest.threeRead p d n hash cyclic w start =ᵈ
      Honest.threeRead p d n hash cyclic other start := by
  rw [← forget,← forget]
  exact (front_two p d n hash cyclic w start other x ok ok').map Prod.snd

end FixedPrior

end DeviceBinding.SharpDate.Privacy
