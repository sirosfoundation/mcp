-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSDatePmRecovery
import DeviceBinding.PSDatePmWallet
import DeviceBinding.PSDateOriginal

/-! # A real issuance and a three-query presentation under a sampled PS key

The prover submits only a raw record before the nonce. On a bad mask
the prover makes no query. To embed the optional wallet into the total
presentation game, the client then returns a rejecting placeholder.
The verifier's own queries remain separate from this prover budget. -/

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

def askIssuer (pk : PS.Public BlsG2 L) :
    OracleComp (Phase1Spec (Address GT L N D) FieldWord BlsG1 BlsG1 Msg L) (Holder L Msg) := do
  let q ← (Phase1Spec (Address GT L N D) FieldWord BlsG1 BlsG1 Msg L).query (.inr M)
  pure ⟨pk,M,q.getD (0,0)⟩

def issueAndPresent :
    UnfAdv H FieldWord BlsG1 BlsG1 Msg Nonce Out (PS.Public BlsG2 L) L where
  St := Holder L Msg
  phase1 pk := askIssuer M pk
  phase2 w n :=
    if C.keep tape.mask then do
      let a ← WordReader.collect (C.queries e w (pack n) digest tape cyclic)
      pure (C.answer w (pack n) digest tape cyclic a)
    else pure (C.answer w (pack n) digest tape cyclic (fun _ => 0))

local notation "A" => C.issueAndPresent e cyclic M pack digest tape

theorem stopped_phase2 (bad : C.keep tape.mask ≠ true) (w : Holder L Msg) (n : Nonce) :
    (A).phase2 w n = pure (C.answer w (pack n) digest tape cyclic (fun _ => 0)) := by
  simp only [issueAndPresent,ite_eq_right bad]

theorem callBounds :
    (∀ pk, IsQueryBoundP ((A).phase1 pk) (fun q => q.isRight = true) 1) ∧
    (∀ pk, IsQueryBoundP ((A).phase1 pk) (· matches .inl (.inr _)) 0) ∧
    ∀ w n, IsQueryBoundP ((A).phase2 w n) (· matches .inr _) 3 := by
  refine ⟨fun _ => ?_,fun _ => ?_,fun w n => ?_⟩
  · simp [issueAndPresent,askIssuer]
  · simp [issueAndPresent,askIssuer]
  · simp only [issueAndPresent]
    split
    · exact isQueryBoundP_bind (m := 0)
        (WordReader.calls (R := FieldWord) (C.queries e w (pack n) digest tape cyclic))
        (fun a _ => isQueryBoundP_pure _ _ 0)
    · exact isQueryBoundP_pure _ _ 3

variable [DecidableEq (Address GT L N D)]

theorem issuedStart (adm : C.admits M) :
    (X).onlineStart J A =
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        pure (k,C.toConfig.issuedHolder base M k v,(fun _ => none),[M])) := by
  classical
  unfold Pair.onlineStart
  apply bind_congr
  intro k
  have allowed : (X).frame.admits M := adm
  simp only [issueAndPresent,askIssuer,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind]
  simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_left allowed,bind_assoc,pure_bind]
  rfl

theorem secondLaw (good : C.keep tape.mask = true) (w : Holder L Msg) (ok : C.Valid e w) (n : Nonce)
    (σ : Cache (Address GT L N D) FieldWord) :
    game2 (C.setting e) σ ((A).phase2 w n) =
      (do
        let z ← (simulateQ roImpl (WordReader.collect (R := FieldWord)
          (C.queries e w (pack n) digest tape cyclic))).run σ
        pure (C.answer w (pack n) digest tape cyclic z.1,z.1)) := by
  simp only [issueAndPresent,ite_eq_left good]
  exact WordReader.respond_law _ _ _ _ (C.readback e w (pack n) digest tape cyclic ok)

end DeviceBinding.PSDatePm.Config
