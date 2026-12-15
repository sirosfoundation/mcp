-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSDatePmOriginal

/-! # The game embedding rejects the abort placeholder

An invalid PM draw fails independently of every verifier read. An
actual wallet reports an abort on this branch and does not send the
placeholder. The equality here concerns only the total game client. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg GT Nonce : Type} (C : Config L N D k Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => Family.Decorated 2 (Packet L N D k Msg)
local notation "X" => C.pair e
local notation "J" => C.toConfig.signer e base


open AcceptedTranscript.G2
local notation "A" => C.issueAndPresent e cyclic M pack digest tape
theorem rejected (w : Holder L Msg) (ok : C.Valid e w) (n : Nonce)
    (bad : C.keep tape.mask ≠ true) (ω v : Fin 3 → FieldWord) :
    (C.setting e).accepts (C.answer w (pack n) digest tape cyclic ω) v ≠ true := by
  intro acc
  rw [StarSetting.accepts,Bool.and_eq_true,List.all_eq_true] at acc
  have pm := acc.2 2 (by simp)
  let s := C.pmStatement w (pack n) digest tape
  let op := C.pmOpening w tape
  let c := scalarAnswer (ω 2)
  let resp := Pseudonym.responseShift c op tape.mask
  have first := congrArg Prod.snd
    (Pseudonym.recompute_honest C.pg (C.pm.native s) op tape.mask
      (C.validWitness e w (pack n) digest tape ok) c)
  change (Pseudonym.representation C.pg (C.pm.native s) _ - _ • (C.pm.native s).target).2 = _ at first
  change (compactScalarWordFS (C.pm.fs C.pg)).accepts s ((c,resp),ω 2) (v 2) = true at pm
  have passed := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp pm).1).1
  change (Pseudonym.fs C.pg).checks (C.pm.native s) (c,resp) = true at passed
  simp only [Pseudonym.fs,resp,first,decide_eq_true_eq] at passed
  exact bad (decide_eq_true passed.2)

variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
theorem stopped_not_accepted (ok : C.Ready M) (bad : C.keep tape.mask ≠ true) :
    Pr{let z ← (X).onlineOriginal J A}[(X).Accepted (C.binds (fun n => (pack n).val)) z] = 0 := by
  apply (prEvent_eq_zero_iff _ _).mpr
  intro z hz h
  unfold Pair.onlineOriginal at hz
  rw [C.issuedStart e base cyclic M pack digest tape ok.admits] at hz
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff,support_map] at hz
  obtain ⟨st,⟨sk,_,v,_,rfl⟩,n,_,a,ha,rfl⟩ := hz
  dsimp only at ha
  rw [C.stopped_phase2 e cyclic M pack digest tape bad] at ha
  simp only [game2,simulateQ_pure,StateT.run_pure,pure_bind,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff] at ha
  obtain ⟨t,_,rfl⟩ := ha
  exact C.rejected e cyclic pack digest tape _ (C.issuedValid e base M ok sk v) n bad _ _ h.1

end DeviceBinding.PSDatePm.Config
