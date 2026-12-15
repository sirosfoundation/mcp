-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmLive
import DeviceBinding.PSDatePmDirect

/-! # The single-call PS trial with direct PM masks

Only the distribution of presentation coins changes. The issuer, the
subsequent nonce, the raw log, both actual plugins and the acceptance
event are the ones in the original online experiment. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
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




open ENNReal
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
local notation "Trial" => fun t => Pair.onlineOriginal X J (C.issueAndPresent e cyclic M pack digest t)
local notation "Good" => fun z => Pair.Accepted X (C.binds (fun n => Subtype.val (pack n))) z ∧ Prod.fst (Prod.snd z) = [M]
variable (ok : C.Ready M)
include ok

theorem directLive :
    Pr{let z ← C.directTapes ok.count >>= (Trial)}[(Good) z] = 1 := by
  refine prEvent_eq_one_of_forall_mem_support _ _ ?_
  intro z hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨t,ht,his⟩ := hz
  have good := C.direct_support ok.count ok.op ht
  rw [C.issuedLaw e base cyclic M pack digest t ok good] at his
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at his
  obtain ⟨k,_,v,_,n,_,r,_,rfl⟩ := his
  have valid := C.issuedValid e base M ok k v
  refine ⟨⟨C.passes e _ (pack n) digest t cyclic valid good r.1,rfl,?_⟩,rfl⟩
  exact (C.nonce e (fun n => (pack n).val) _ n).mpr rfl

end DeviceBinding.PSDatePm.Config
