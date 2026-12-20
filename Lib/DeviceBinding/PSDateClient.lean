-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.PSDateRecovery
import DeviceBinding.PSDateWallet
import Socket.Credential.WordReader

/-! # One actual PS issuance before a new nonce, followed by two reads

The first stage requests one raw record with no hash queries. The second
stage receives the public key and signature but no signing key or issuer
state. It uses a fixed typed tape and the supplied public envelope digest.
An out-of-policy refusal has an arbitrary fallback in this total client.
We prove that branch is never reached on an admitted input. -/

namespace DeviceBinding.PSDate.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT Nonce : Type} (C : Config L N D Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => BbsDate.Decorated (Packet L N D Msg)
local notation "X" => C.pair e
local notation "J" => C.signer e base

def askIssuer (pk : PS.Public BlsG2 L) :
    OracleComp (Phase1Spec (Address GT L N D) FieldWord BlsG1 BlsG1 Msg L) (Holder L Msg) := do
  let q ← (Phase1Spec (Address GT L N D) FieldWord BlsG1 BlsG1 Msg L).query (.inr M)
  pure ⟨pk,M,q.getD (0,0)⟩

def issueAndPresent :
    UnfAdv H FieldWord BlsG1 BlsG1 Msg Nonce Out (PS.Public BlsG2 L) L where
  St := Holder L Msg
  phase1 pk := askIssuer M pk
  phase2 w n := do
    let a ← WordReader.collect (C.queries w (pack n) digest tape e cyclic)
    pure (C.answer w (pack n) digest tape cyclic a)

local notation "A" => C.issueAndPresent e cyclic M pack digest tape

theorem callBounds :
    (∀ pk, IsQueryBoundP ((A).phase1 pk) (fun q => q.isRight = true) 1) ∧
    (∀ pk, IsQueryBoundP ((A).phase1 pk) (· matches .inl (.inr _)) 0) ∧
    ∀ w n, IsQueryBoundP ((A).phase2 w n) (· matches .inr _) 2 := by
  refine ⟨fun _ => ?_,fun _ => ?_,fun w n => ?_⟩
  · simp [issueAndPresent,askIssuer]
  · simp [issueAndPresent,askIssuer]
  · exact isQueryBoundP_bind (m := 0)
      (WordReader.calls (R := FieldWord) (C.queries w (pack n) digest tape e cyclic))
      (fun a _ => isQueryBoundP_pure _ _ 0)

def issuedHolder (k : PS.Secret BLSScalar L) (v : BLSScalarˣ) : Holder L Msg :=
  ⟨PS.publicKey C.base k,M,PS.sign k (C.encode ∘ M) ((v : BLSScalar) • base.val)⟩

variable [DecidableEq (Address GT L N D)]

theorem issuedStart (adm : C.admits M) :
    (X).onlineStart J A =
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        pure (k,C.issuedHolder base M k v,(fun _ => none),[M])) := by
  classical
  unfold Pair.onlineStart
  apply bind_congr
  intro k
  have allowed : (X).frame.admits M := adm
  simp only [issueAndPresent,askIssuer,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind]
  simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_left allowed,bind_assoc,pure_bind]
  rfl

theorem secondLaw (w : Holder L Msg) (ok : C.Valid w e) (n : Nonce)
    (σ : Cache (Address GT L N D) FieldWord) :
    game2 (C.setting e) σ ((A).phase2 w n) =
      (do
        let z ← (simulateQ roImpl (WordReader.collect (R := FieldWord)
          (C.queries w (pack n) digest tape e cyclic))).run σ
        pure (C.answer w (pack n) digest tape cyclic z.1,z.1)) :=
  WordReader.respond_law _ _ _ _ (C.readback w (pack n) digest tape e cyclic ok)

end DeviceBinding.PSDate.Config
