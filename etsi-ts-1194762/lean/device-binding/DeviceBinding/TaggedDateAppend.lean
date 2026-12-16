-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TaggedAppend
import DeviceBinding.TaggedDateBbs
import DeviceBinding.TaggedDatePS

/-! # DATE as an added read

The real prefix here retains the full core reply, even if the core
will reject. No assertion about a prefix that has already erased it. -/
namespace DeviceBinding
open Star Socket Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec BbsVectorPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

namespace BbsDate.Config.Single

theorem append_date {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N) (σ : Table) :
    p.run w σ =ᵈ (Tagged.runOne σ (p.taggedCore w) >>= fun z =>
      Tagged.extend p.taggedJoin (fun _ (_ : Unit) => p.taggedDate w)
        (z.1.map (fun a => (a,())),z.2)) := by
  rw [p.tagged_run]
  apply Tagged.play_append
  exact fun _ => ⟨_,rfl⟩

end BbsDate.Config.Single
namespace PSDate.Config

theorem append_date {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)
    [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT L N D)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : Holder L Msg) (n : PluginNonce) (h : BindingDigest) (r : Fin N → BLSScalar)
    (σ : Table GT L N D) (ok : C.Valid w e) :
    C.startAt e cyclic w n σ h r =ᵈ
      (Tagged.runOne σ (C.taggedCore e w n h r) >>= fun z =>
        Tagged.extend (C.taggedJoin e w n h r)
          (fun _ (_ : Unit) => C.taggedDate cyclic w n h r) (z.1.map (fun a => (a,())),z.2)) := by
  rw [C.tagged_run e cyclic w n h r σ ok]
  apply Tagged.play_append
  exact fun _ => ⟨_,rfl⟩

end PSDate.Config
end DeviceBinding
