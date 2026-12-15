-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourTypedRelease

/-! # Public projection of the native device view

Only the original public device view, public frame parameters and
fixed limb count are read. The candidate accumulator, signing secret,
opening tape, challenge values and successful log are unavailable.
The response fields come from the standard device frame writer. -/

namespace DeviceBinding.PSFour.Typed

open Socket AcceptedTranscript AcceptedTranscript.G2 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {N limbs reps : ℕ} (req : FixedDeviceRequest limbs N) (context : Octets)
    (points : Fin N → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt)

open SharedBitLocalPrivacy SharedBitFSPrivacy SharedBitWirePrivacy
variable {cfg : TransferConfig} (C : Context BlsG1 TomPoint cfg)
    (n : PluginNonce) (U : Fin C.stmt.commitments.length → TomPoint)
    {K : P256Point} {tr : TransferSelectionView BlsG1 TomPoint}
    {body : BodyView TomPoint} {xs : List TransferPayload}
local notation "R" => installed (reps := cfg.reps) req context

structure LocalReturn (req : FixedDeviceRequest limbs N) (context : Octets)
    (cfg : TransferConfig) where
  msg : (installed (reps := cfg.reps) req context).Stmt
  head : (installed (reps := cfg.reps) req context).First
  responses : DeviceResponses limbs cfg.reps

def readRaw (b : ByteArray) (t : DeviceBindingTailBytes) (z : DeviceResponses limbs cfg.reps) :
    Option (LocalReturn req context cfg) :=
  if hm : ((R).decodeMessage b).isSome then
    if hf : ((R).readTail t).isSome then
      some ⟨⟨b,Option.isSome_iff_exists.mp hm⟩,⟨t,Option.isSome_iff_exists.mp hf⟩,z⟩
    else none
  else none

theorem readRaw_eq (s : (R).Stmt) (a : (R).First) (z : DeviceResponses limbs cfg.reps) :
    readRaw (cfg := cfg) req context s.val a.val z = some ⟨s,a,z⟩ := by
  unfold readRaw
  rw [dite_eq_left (Option.isSome_iff_exists.mpr s.property),dite_eq_left (Option.isSome_iff_exists.mpr a.property)]

def recoverView (hlen : C.stmt.commitments.length = limbs)
    (view : View BlsG1 TomPoint C.stmt.commitments.length) : Option (LocalReturn req context cfg) := do
  let (s,_,_,_) ← view.2
  let f ← frameDeviceView cfg view
  let z := cast (congrArg (fun m => DeviceResponses m cfg.reps) hlen) f.responses
  readRaw req context (C.message view.1 s) f.wire.tail z

theorem recoverView_eq (hlen : C.stmt.commitments.length = limbs)
    {words : ChallengeWords .sharedBit C.stmt.commitments.length cfg.reps cfg.bc}
    (v : AcceptedView C U salt K tr xs body words)
    (selected : tr.selected = some xs)
    (s : (R).Stmt) (f : (R).First)
    (raw : s.val = C.message U salt)
    (address : (R).mixedHashIn s f =
      .inr (C.message U salt,(frameDeviceProof salt v.first v.response).wire.tail)) :
    recoverView req context C hlen (U,some (salt,K,tr,body)) =
      some ⟨s,f,cast (congrArg (fun m => DeviceResponses m cfg.reps) hlen) v.response⟩ := by
  have ht : f.val = (frameDeviceProof salt v.first v.response).wire.tail :=
    congrArg Prod.snd (Sum.inr.inj address)
  unfold recoverView
  simp only [Option.bind_eq_bind,Option.bind_some,frameDeviceView_of_accepted C v selected]
  rw [← raw,← ht]
  apply readRaw_eq

end DeviceBinding.PSFour.Typed
