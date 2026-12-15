-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixChecks

/-! # Exact criterion for accepting the replacement credential

With equal replies on the three unchanged queries and any new core
reply, the replacement verifies exactly when its PS check does.
This is a statements-and-answers lemma and does not change a table. -/

namespace DeviceBinding.PSFour.Six
open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
variable (p : Parameters) (n : Nonce)
local notation "Base" => Parameters.base p policy.readDisclosed n
local notation "Codec" => G9.deviceCodec Base
local notation "S" => setup p n

local notation "Output" => RegisteredWireOutput Base date p.pm p.digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "D" => runtimeDevicePort Base O
variable (o : RegisteredWireOutput (p.base policy.readDisclosed n) date p.pm p.digest) (pk : PS.Public BlsG2 6) (auth : PS.Proof BLSScalar BlsG1 6 6)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT) {profile : Profile}
local notation "R" => packet p n o pk auth
local notation "W" => (fun o : Output => RegisteredWireOutput.width o)
local notation "V" => registeredScalarPorts Base e p.bp₂ O W date p.pm (originalScalarReads Base date p.pm p.digest)
local notation "M" => (deviceSignatureRepresentative ∘ p.digest)
local notation "keyAt" => keys Codec V D
local notation "checkAt" => nativeCheckAt (profile := profile) Codec V D
  p256_order_annihilates M p.ped tomGT tomHT
local notation "Answer" => MixedChallenge profile 4 cfg.reps cfg.bc
local notation "verdict" => nativeAccepts (profile := profile) Codec V D
  p256_order_annihilates M p.ped tomGT tomHT (fun _ => true) (fun _ => True)
local notation "P" => Setup.setting (profile := profile) S e

variable (a : Fin 4 → MixedChallenge profile 4 cfg.reps cfg.bc)
local notation "z" => (R,a)

variable [DecidableEq (MixedChallenge profile 4 cfg.reps cfg.bc)]
  (b : Fin 4 → MixedChallenge profile 4 cfg.reps cfg.bc)

theorem replace_iff
    (accepted : verdict o (fun i => mixedReply (keyAt i o) (a i)) = true)
    (pluginsAgree : ∀ i : Fin 3, b i.succ = a i.succ) :
    (P).accepts (R,b) b = true ↔
      ((config p).family.verifier e).accepts ((config p).coreView (R).scalar)
        auth (bbsScalarView (b 0).1) = true := by
  have rest := List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2
  have core :
      ((P).fs 0).accepts ((P).stmt 0 (R,b)) ((P).proof 0 (R,b)) (b 0) =
        ((config p).family.verifier e).accepts ((config p).coreView (R).scalar)
          auth (bbsScalarView (b 0).1) :=
    mixedScalar_accepts ((config p).family.verifier e) ((config p).coreView (R).scalar) auth (b 0)
  rw [Star.StarSetting.accepts,Bool.and_eq_true,List.all_eq_true]
  constructor
  · intro h
    exact core.symm.trans (h.2 0 (List.mem_finRange _))
  · intro ps
    refine ⟨((S).coherent _).mpr (coherent p n o pk auth),?_⟩
    intro i _
    cases i using Fin.cases with
    | zero => exact core.trans ps
    | succ i =>
      rw [sameChecks p n o pk auth e b i,pluginsAgree]
      exact rest i.succ (List.mem_finRange _)

end DeviceBinding.PSFour.Six
