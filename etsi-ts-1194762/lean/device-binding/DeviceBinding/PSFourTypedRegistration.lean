-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourTypedContext
import DeviceBinding.PSFourSetting

/-! # A single typed configuration before the challenge nonce

The fixed decoder checks the registered plugin fields. The nonce is
read separately from the retained raw device message. Both the PS
statement and the hashed envelope use the same public request context.
The issuer key is checked separately by the PS verifier. -/

namespace DeviceBinding.PSFour.Typed

open Socket AcceptedTranscript AcceptedTranscript.G2 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {N limbs reps : ℕ} (req : FixedDeviceRequest limbs N) (context : Octets)
    (points : Fin N → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt)

def installed : DeviceCanonicalCodecs BlsG1 TomPoint limbs reps N :=
  let fixed := codec (reps := reps) { req with nonce := ByteArray.empty } context
  { fixed with readMessage := fun raw =>
    (fixed.readMessage raw).map (fun d => { d with nonce := ByteArray.empty }) }

def nonceAt (s : (installed (reps := reps) req context).Stmt) : Option Octets :=
  (readMessageFields s.val).map MessageFields.nonce

variable {L D k : ℕ} {Msg : Type} {cfg : TransferConfig}
    (S : Setup L N D k limbs Msg TomPoint cfg)

/-- Change only the context and device message reader. Preserve the signed
positions, policy, group parameters and scalar verifier definitions. -/
noncomputable def configure : Setup L N D k limbs Msg TomPoint cfg where
  C := { S.C with context := context }
  codec := installed S.codec.request context
  distinct := S.distinct
  admitted := S.admitted
  order := p256_order_annihilates
  messageHash := deviceSignatureRepresentative ∘ S.digest
  G := tomGT
  H := tomHT
  digest := S.digest
  readNonce := nonceAt S.codec.request context

variable (n : PluginNonce) {raw : ByteArray}

def frameAt := frameDeviceMessage (fields {req with nonce := bytes n.val} context points T salt)

theorem parse_at (ok : frameAt req context points T salt n = some raw) :
    (installed (reps := reps) req context).decodeMessage raw =
      some (decoded {req with nonce := ByteArray.empty} context points T salt) := by
  have hr : parse (limbs := limbs) (N := N) context raw =
      some (decoded {req with nonce := bytes n.val} context points T salt) := by
    unfold frameAt at ok
    simp [parse,readMessageFields_frame ok,fields,envelope,readPoints,readTom,bytes_octets,decoded]
  simp [DeviceCanonicalCodecs.decodeMessage,installed,codec,hr,decoded]

def statement (ok : frameAt req context points T salt n = some raw) :
    (installed (reps := reps) req context).Stmt :=
  ⟨raw,_,parse_at req context points T salt n ok⟩

theorem actual (ok : frameAt req context points T salt n = some raw) :
    let reader := installed (reps := reps) req context
    let s := statement (reps := reps) req context points T salt n ok
    DeviceCanonicalCodecs.Stmt.decoded reader s =
      decoded {req with nonce := ByteArray.empty} context points T salt ∧
    nonceAt req context s = some n.val := by
  refine ⟨Option.some.inj (((installed (reps := reps) req context).stmt_decodes _).symm.trans
    (parse_at req context points T salt n ok)),?_⟩
  unfold frameAt at ok
  change (readMessageFields raw).map MessageFields.nonce = _
  rw [readMessageFields_frame ok]
  simp [fields,octets,bytes]

end DeviceBinding.PSFour.Typed
