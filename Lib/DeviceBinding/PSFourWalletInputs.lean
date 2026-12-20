-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOriginal
import DeviceBinding.PSDatePmWallet

/-! # A typed PS wallet on a native device message

The source of the credential, context and openings is the PS holder.
The digest is computed from the envelope decoded by the configured
device reader. The three scalar queries require no device responses.
The device is checked at its own tagged input. -/

namespace DeviceBinding.PSFour.Setup

open Star Socket Socket.Credential AcceptedTranscript CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {L N D k limbs : ℕ} {Msg Tom : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg Tom cfg) {profile : Profile}
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (w : PSDate.Holder L Msg) (nonce : PluginNonce)
    (t : S.C.Tape) (cyclic : Function.Bijective (fun r : BLSScalar => r • S.C.pg.Y1))
    (msg : S.codec.Stmt) (first : S.codec.First)
    (resp : DeviceResponses limbs cfg.reps)
local notation "A" => MixedChallenge profile limbs cfg.reps cfg.bc
local notation "decodedMsg" => DeviceCanonicalCodecs.Stmt.decoded S.codec msg
local notation "framed" => S.digest (DecodedDeviceMessage.env decodedMsg)

noncomputable def walletQueries : Fin 4 → Address GT L N D :=
  Fin.lastCases (.inr (S.codec.mixedHashIn msg first)) (fun i =>
    translate (S.C.queries e w nonce framed t cyclic i))

variable (a : Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc)
local notation "scalars" => (fun i : Fin 3 => Prod.fst (a (Fin.castSucc i)))

noncomputable def walletPacket : S.Packet :=
  ⟨(S.C.answer w nonce framed t cyclic scalars).1,msg,first,resp⟩

local notation "out" => S.walletPacket w nonce t cyclic msg first resp a
local notation "ask" => S.walletQueries e w nonce t cyclic msg first

theorem wallet_reads (ok : S.C.Valid e w) (i : Fin 4) :
    S.keys e out i = ask i := by
  cases i using Fin.lastCases with
  | last =>
    simp only [keys,walletQueries,Fin.lastCases_last,walletPacket]
  | cast j =>
    rw [S.scalarAddress e out scalars j, walletQueries,Fin.lastCases_castSucc]
    apply congrArg translate
    change (S.C.setting e).hashOf j (S.C.answer w nonce framed t cyclic scalars) = _
    exact S.C.readback e w nonce framed t cyclic ok scalars j

variable [AddCommGroup Tom] [Module TomScalar Tom]
  [DecidableEq (MixedChallenge profile limbs cfg.reps cfg.bc)]

theorem wallet_checks (ok : S.C.Valid e w)
    (keep : S.C.keep t.mask = true)
    (linked : PS.commitments S.C.pg S.C.pos (S.C.toConfig.fullVector w) t.two.opening =
        (decodedMsg).coreCommitments)
    (read : S.readNonce msg = some nonce.val)
    (device : (S.codec.compactFS (profile := profile) S.order S.messageHash S.C.pg S.G S.H).accepts
      msg ⟨first,resp,a 3⟩ (a 3) = true) :
    (S.setting e).accepts (out,a) a = true := by
  refine (S.accepts e (out,a) a).mpr ⟨⟨linked,rfl,read⟩,rfl,?_,?_⟩
  · exact S.C.passes e w nonce framed t cyclic ok keep scalars
  · exact (S.deviceAccepts_iff e (out,a)).mp device

end DeviceBinding.PSFour.Setup
