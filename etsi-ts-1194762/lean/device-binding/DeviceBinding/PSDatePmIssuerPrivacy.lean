-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmIssuerStopped
import DeviceBinding.PSDateIssuerPrivacy

/-! # Exact public laws of triples after actual PS issuance

The simulator sees only the sampled public key, nonce, public request,
raw disclosures and scoped pseudonym. The claim includes a visible
wallet stop and the wallet table. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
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
open PSDate.Config (fresh_step)
local notation "A" => C.issueAndPresent e cyclic M pack digest tape
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
local notation "Transcript" => View GT L N D k Msg
local notation "Cache₃" => Table GT L N D

local notation "Observation" => IssuedView GT L N D k Msg Nonce

noncomputable def simulateIssued (pk : PS.Public BlsG2 L) (shown : Fin D → Msg)
    (ny : BlsG1) (n : Nonce) : ProbComp Observation :=
  presentView pk n <$> C.tableSim e cyclic base.val ⟨⟨pk,shown,pack n,digest⟩,ny⟩

noncomputable def simulateDirect (h : 1 ≤ k) (pk : PS.Public BlsG2 L) (shown : Fin D → Msg)
    (ny : BlsG1) (n : Nonce) : ProbComp Observation :=
  presentView pk n <$> (completeView (fun _ => none) <$>
    C.directSim e cyclic base.val h ⟨⟨pk,shown,pack n,digest⟩,ny⟩)

variable (ok : C.Ready M) (gen : Function.Surjective fun a : BLSScalar => a • base.val)
include ok gen

theorem issued_privacy :
    C.playIssued e base cyclic M pack digest C.tapes =ᵈ
      (do
        let pk ← C.toConfig.publicKeys
        let n ← $ᵗ Nonce
        C.simulateIssued e base cyclic pack digest pk (M ∘ C.rev) (C.polynomial (C.encode ∘ M)) n) := by
  refine (C.issued_observation e base cyclic M pack digest ok _).trans ?_
  rw [PSDate.Config.publicKeys,bind_map_left]
  refine EvalDistEq.bind_right _ fun sk => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ((J).draw sk) _)
  refine EvalDistEq.bind_right _ fun v => ?_
  refine EvalDistEq.bind_right _ fun n => ?_
  let w := C.toConfig.issuedHolder base M sk v
  exact (C.table_privacy e w (pack n) digest cyclic base.val gen
    (C.issuedValid e base M ok sk v)).map (presentView w.key n)

theorem direct_issued_privacy :
    C.playIssued e base cyclic M pack digest (C.directTapes ok.count) =ᵈ
      (do
        let pk ← C.toConfig.publicKeys
        let n ← $ᵗ Nonce
        C.simulateDirect e base cyclic pack digest ok.count pk (M ∘ C.rev)
          (C.polynomial (C.encode ∘ M)) n) := by
  refine (C.issued_observation e base cyclic M pack digest ok _).trans ?_
  rw [PSDate.Config.publicKeys,bind_map_left]
  refine EvalDistEq.bind_right _ fun sk => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ((J).draw sk) _)
  refine EvalDistEq.bind_right _ fun v => ?_
  refine EvalDistEq.bind_right _ fun n => ?_
  let w := C.toConfig.issuedHolder base M sk v
  exact (C.direct_empty e w (pack n) digest cyclic base.val ok.count gen
    (C.issuedValid e base M ok sk v)).map (presentView w.key n)

end DeviceBinding.PSDatePm.Config
