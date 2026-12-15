-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourHolderPorts
import DeviceBinding.PSDateClient

/-! # The real PS four-entry issuance prefix

One request is allowed before the nonce. No core challenge is made
and no device material is sent to the issuer beyond the raw record.
The later program runs with a public key and the actual reply only. -/

namespace DeviceBinding.PSFour

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

variable {L N D k limbs : ℕ} {Msg Tom GT : Type} {cfg : TransferConfig}
variable (S : Setup L N D k limbs Msg Tom cfg)

namespace HolderPorts
open OracleComp OracleSpec
variable {profile : Profile} {Nonce : Type} (M : Fin L → Msg)
local notation "H" => Address GT L N D
local notation "A" => MixedChallenge profile limbs cfg.reps cfg.bc

variable (after : PSDate.Holder L Msg → Nonce →
    OracleComp (ProverSpec (PSFour.Address GT L N D) (MixedChallenge profile limbs cfg.reps cfg.bc))
      S.Packet)

def ask (pk : PS.Public BlsG2 L) :
    OracleComp (Phase1Spec (PSFour.Address GT L N D)
      (MixedChallenge profile limbs cfg.reps cfg.bc) BlsG1 BlsG1 Msg L) (PSDate.Holder L Msg) := do
  let q ← (Phase1Spec (PSFour.Address GT L N D)
    (MixedChallenge profile limbs cfg.reps cfg.bc) BlsG1 BlsG1 Msg L).query (.inr M)
  pure ⟨pk,M,q.getD (0,0)⟩

def client :
    UnfAdv H A BlsG1 BlsG1 Msg Nonce S.Packet (PS.Public BlsG2 L) L where
  St := PSDate.Holder L Msg
  phase1 pk := ask M pk
  phase2 := after

theorem calls :
    (∀ pk, IsQueryBoundP ((client S M after).phase1 pk) (fun q => q.isRight = true) 1) ∧
    ∀ pk, IsQueryBoundP ((client S M after).phase1 pk) (· matches .inl (.inr _)) 0 := by
  constructor <;> intro pk <;> simp [client,ask]

variable [AddCommGroup GT] [Module BLSScalar GT] [AddCommGroup Tom] [Module TomScalar Tom]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT L N D)]
local notation "X" => S.pair (profile := profile) e
local notation "J" => S.C.toConfig.signer e base

noncomputable def issuancePrefix :=
  (X).onlineStart J (Decoration.client (S.keys e) (client S M after))

theorem start (adm : S.C.admits M) :
    issuancePrefix S M after e base =
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        pure (k,S.C.toConfig.issuedHolder base M k v,(fun _ => none),[M])) := by
  classical
  unfold issuancePrefix Pair.onlineStart
  apply bind_congr
  intro k
  have allowed : (X).frame.admits M := adm
  simp only [Decoration.client,client,ask,simulateQ_bind,simulateQ_spec_query,simulateQ_pure,
    StateT.run_bind,StateT.run_pure,bind_assoc,pure_bind]
  simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_left allowed,bind_assoc,pure_bind]
  rfl

end HolderPorts
end DeviceBinding.PSFour
