-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpKeyedDateExact
import DeviceBinding.SharpHonestPairs
import DeviceBinding.SharpReplayProvenance
import DeviceBinding.SharpKeyedLog

/-! The submitted credential on a fixed honest tape. All three native
pairs come from the public run. No binding, signature hardness, log or
noncollision hypothesis is needed to identify the actual output. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Honest
variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d) (x : BLSScalar)

local notation "A" => Replay.respond p d n hash cyclic w r
local notation "F" => front p d n hash (walletPoints p n w (Honest.Draw.t r) (Honest.Draw.rho r))

variable [DecidableEq Address] (σ : Replay.Table)
local notation "P" => Replay.threeCalls p d n hash cyclic w r
local notation "T" => Replay.trial p d n hash σ P 3

theorem honest_report (ok : Eligible p d w r.t r.rho x) {z} (hz : z ∈ support T)
    {s} (got : z.1.2 = some s) :
    report p d n hash z.1.1.1 s = .credential w r.rho := by
  obtain ⟨native,a,b,orig,holder,validity,date,_⟩ :=
    Replay.same_tape p d n hash cyclic w r σ hz got
  have packet : z.1.1.1 = A a := congrArg Prod.fst orig
  have read := from_pairs p d n hash cyclic w r (a 0) (a 1) (a 2) (b 0) (b 1) (b 2)
    _ _ _ packet validity holder native.validity native.holder
  refine report_of_reads p d n hash w _ _ read.credential_eq r.rho read.opening_eq
    read.first_ne read.third_ne ?_
  have compatible := native.datePair
  rw [packet,date] at compatible ⊢
  exact exact_date p d n hash cyclic w r x ok a b compatible

theorem honest_valid (ok : Eligible p d w r.t r.rho x) {z} (hz : z ∈ support T)
    {s} (got : z.1.2 = some s) :
    submit p d n hash z.1 = some (.credential w r.rho) ∧
    Valid p d n hash z.1.1.1 s x w r.rho := by
  have rep := honest_report p d n hash cyclic w r x σ ok hz got
  have nz : p.pg.Y1 ≠ 0 := by
    intro h
    exact zero_ne_one (cyclic.injective (show (0 : BLSScalar) • p.pg.Y1 = 1 • p.pg.Y1 by simp [h]))
  have chk := report_checked p d n hash z.1.1.1 s x z.1.1.2
    (Replay.three_pass p d n hash cyclic w r σ x ok _ hz)
    (Replay.same_tape p d n hash cyclic w r σ hz got).1 nz
  rw [rep] at chk
  exact ⟨by unfold submit; rw [got,Option.map_some,rep],chk⟩

theorem honest_delivered (ok : Eligible p d w r.t r.rho x)
    {Raw : Type} (policy : Policy Raw) (log : Online.Log Raw)
    (logged : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (mem : subject p w ∈ Online.inputs log)
    {z} (hz : z ∈ support T) (found : Replay.Found p d n hash z.1.1 z.1.2) :
    Delivered p d n hash x policy log z.1 ∧ submit p d n hash z.1 = some (.credential w r.rho) := by
  obtain ⟨s,got,native⟩ := found
  obtain ⟨sub,valid⟩ := honest_valid p d n hash cyclic w r x σ ok hz got
  cases eq : selectRow p log w with
  | none => exact ((absent p log w).mp eq mem).elim
  | some a =>
    exact ⟨⟨s,w,r.rho,a,got,native,sub,valid,selectRow_sound p x policy log logged w eq⟩,sub⟩

end DeviceBinding.SharpDate.Keyed
