-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourTypedRelease
import DeviceBinding.PSFourTypedMessage

/-! # A returned shared-bit device slot under the independent PS context

The prover samples its signature, first messages and retries using the
existing device stage. We retain the exact message and final cache read.
The selected transfer set and successful signature are still required. -/

namespace DeviceBinding.PSFour.Typed

open Socket AcceptedTranscript AcceptedTranscript.G2 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {N limbs reps : ℕ} (req : FixedDeviceRequest limbs N) (context : Octets)
    (points : Fin N → BlsG1) (T : Fin limbs → TomPoint) (salt : DeviceSignatureSalt)

open SharedBitLocalPrivacy SharedBitFSPrivacy SharedBitWirePrivacy
variable {cfg : TransferConfig} (pg : PedGens BlsG1) (cap sets : ℕ)
    (hash : ByteArray → BindingDigest) (n : PluginNonce)

open OracleComp OracleSpec
local notation "C" => localDevice (cfg := cfg) req context points pg cap sets hash n
local notation "R" => installed (reps := cfg.reps) req context
local notation "width" => count (cfg := cfg) req context points pg cap sets hash n
local notation "A" => MixedChallenge Profile.sharedBit limbs cfg.reps cfg.bc

def Delivered (cache : Cache Key (MixedChallenge .sharedBit limbs cfg.reps cfg.bc))
    (K : P256Point) (raw : ByteArray) : Prop :=
  ∃ (s : (R).Stmt) (f : (R).First) (z : DeviceResponses limbs cfg.reps)
      (a : MixedChallenge .sharedBit limbs cfg.reps cfg.bc),
    s.val = raw ∧
    nonceAt req context s = some n.val ∧
    (DeviceCanonicalCodecs.Stmt.decoded R s).coreCommitments = points ∧
    (DeviceCanonicalCodecs.Stmt.decoded R s).env = bytes (envelope context points) ∧
    ((R).nativeFirst s f).noncePoint = K ∧
    cache ((R).mixedHashIn s f) = some a ∧
    ((R).compactFS p256_order_annihilates (deviceSignatureRepresentative ∘ hash)
      pg tomGT tomHT).accepts s ⟨f,z,a⟩ a = true

noncomputable def widen {cfg : TransferConfig} {m l : ℕ} (h : m = l)
    (b : Cache Key (MixedChallenge .sharedBit m cfg.reps cfg.bc)) :
    Cache Key (MixedChallenge .sharedBit l cfg.reps cfg.bc) :=
  fun i => (b i).map (cast (congrArg (fun x => MixedChallenge .sharedBit x cfg.reps cfg.bc) h))

theorem delivered (fit : Fits req context)
    (w : Witness C) (adm : Admitted C w)
    (cache : Cache Key (MixedChallenge .sharedBit (C).stmt.commitments.length cfg.reps cfg.bc))
    (allowed : cfg.bx = 64 ∨ cfg.bx = 96 ∨ cfg.bx = 128) (valid : cfg.Valid)
    (size : limbs = 2 * ((256 + cfg.bx - 1) / cfg.bx))
    {result : Output BlsG1 TomPoint Key cfg (C).stmt.commitments.length
      (MixedChallenge .sharedBit (C).stmt.commitments.length cfg.reps cfg.bc)}
    (sample : result ∈ support (realMixed registeredDevicePointEncoding C w cache))
    {U : Fin (C).stmt.commitments.length → TomPoint} {K : P256Point}
    {tr : TransferSelectionView BlsG1 TomPoint} {body : BodyView TomPoint} {xs : List TransferPayload}
    (returned : result.view = (U, some (salt, K, tr, body))) (selected : tr.selected = some xs) :
    Delivered (cfg := cfg) req context points pg hash n (widen (cfg := cfg) width result.cache)
      K ((C).message U salt) := by
  obtain ⟨a,v,_,_,_,_,cached⟩ := realMixed_success_frame C w adm cache
    (show tomGT ≠ 0 from WeierstrassCurve.Affine.Point.some_ne_zero _) rfl allowed valid ((width).trans size) sample returned selected
  obtain ⟨s,f,raw,nonce,core,env,point,key,tested⟩ :=
    release req context points salt C n U width
      (message req context points salt pg cap sets hash n fit U) rfl rfl a v
  refine ⟨s,f,_,_,raw,nonce,core,env,point,?_,tested⟩
  rw [key]
  unfold widen
  rw [cached]
  rfl

end DeviceBinding.PSFour.Typed
