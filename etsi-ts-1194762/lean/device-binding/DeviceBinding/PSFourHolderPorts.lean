-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOriginal
import DeviceBinding.PSDateWallet

/-! # Construct the typed packet without any issuer secret

The holder needs its actual credential, plugin data and the blindings.
Its query is fixed before the new core challenge. This module does
not need BBS issuer parameters, a BBS credential, or a signing log. -/

namespace DeviceBinding.PSFour

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000

variable {L N D k limbs : ℕ} {Msg Tom GT : Type} {cfg : TransferConfig}
variable (S : Setup L N D k limbs Msg Tom cfg)

structure HolderPorts where
  nonce : PluginNonce
  dateProof : Agm.Range.Proof BLSScalar BlsG1
  nym : BlsG1
  pmProof : Pseudonym.Proof BLSScalar k
  message : S.codec.Stmt
  first : S.codec.First
  response : DeviceResponses limbs cfg.reps

namespace HolderPorts

variable {S} (v : HolderPorts S) (w : PSDate.Holder L Msg)
    (r : Fin N → BLSScalar) (ρ : BLSScalarˣ) (t : BLSScalar)
    (mask : PS.Secrets BLSScalar L N)
local notation "msg" => (S.C.encode ∘ w.record)
local notation "pts" => PS.blind w.signature (ρ : BLSScalar) t

noncomputable def statement : PSDate.Core L N D :=
  ⟨w.key,(S.C.context,S.digest (DeviceCanonicalCodecs.Stmt.decoded S.codec v.message).env,v.nonce),
    S.C.pos,(DeviceCanonicalCodecs.Stmt.decoded S.codec v.message).coreCommitments,
    S.C.rev,msg ∘ S.C.rev⟩

noncomputable def answer (a : FieldWord) : S.Packet where
  scalar :=
    { issuer := w.key
      commitments := (v.statement w).commitments
      disclosed := w.record ∘ S.C.rev
      digest := S.digest (DeviceCanonicalCodecs.Stmt.decoded S.codec v.message).env
      nonce := v.nonce
      auth := PS.respond pts mask (msg,t,r) (scalarAnswer a)
      dateProof := v.dateProof
      nym := v.nym
      pmProof := v.pmProof }
  message := v.message
  first := v.first
  response := v.response

theorem coreView (a : FieldWord) :
    S.C.coreView (v.answer w r ρ t mask a).scalar = v.statement w := rfl

theorem consistent (hn : S.readNonce v.message = some v.nonce.val) (a : FieldWord) :
    S.Coherent (v.answer w r ρ t mask a) := ⟨rfl,rfl,hn⟩

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

noncomputable def announcement : PSDate.Core L N D × PSDate.First GT N D :=
  (v.statement w,PS.announcement e S.C.base S.C.pg (v.statement w) pts mask)

theorem readback (valid : PS.verify e S.C.base w.key msg w.signature)
    (opens : PS.commitments S.C.pg S.C.pos msg r = (v.statement w).commitments)
    (a : FieldWord) :
    S.keys e (v.answer w r ρ t mask a) 0 = Sum.inl (v.announcement w ρ t mask e) := by
  have ok : PS.Admitted e S.C.base S.C.pg (v.statement w) w.signature msg r := ⟨valid,rfl,opens⟩
  have E := PS.agreed_first e _ _ (v.statement w) t mask ok ρ.ne_zero (scalarAnswer a)
  exact congrArg (fun first => Sum.inl (v.statement w,first)) E

end HolderPorts
end DeviceBinding.PSFour
