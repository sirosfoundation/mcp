-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.PSDateClient

/-! # Nonvacuity in the original two-stage PS and DATE experiment

For an admitted raw record in the DATE interval, the actual online game
issues it under the sampled key and accepts with probability one.
No validity premise on an issued credential or on an answer is needed. -/

namespace DeviceBinding.PSDate.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT Nonce : Type} (C : Config L N D Msg)
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) (pack : Nonce → PluginNonce)
    (digest : BindingDigest) (tape : C.Tape)

local notation "H" => Address GT L N D
local notation "Out" => BbsDate.Decorated (Packet L N D Msg)
local notation "X" => C.pair e
local notation "J" => C.signer e base


local notation "A" => C.issueAndPresent e cyclic M pack digest tape
variable [DecidableEq (Address GT L N D)] [SampleableType Nonce]
    (adm : C.admits M)
    (lo : C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val)
    (hi : (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi)

include lo hi in
omit [DecidableEq (Address GT L N D)] [SampleableType Nonce] in
theorem issuedValid (k : PS.Secret BLSScalar L) (v : BLSScalarˣ) :
    C.Valid (C.issuedHolder base M k v) e :=
  ⟨PS.sign_correct e C.base k _ _ (smul_ne_zero v.ne_zero base.property),lo,hi⟩

include lo hi adm

theorem issuedLaw :
    (X).onlineOriginal J A =
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        let n ← $ᵗ Nonce
        let w := C.issuedHolder base M k v
        let z ← (simulateQ roImpl (WordReader.collect (R := FieldWord)
          (C.queries w (pack n) digest tape e cyclic))).run (fun _ => none)
        pure (k,[M],n,C.answer w (pack n) digest tape cyclic z.1,z.1)) := by
  unfold Pair.onlineOriginal
  rw [C.issuedStart e base cyclic M pack digest tape adm]
  simp only [bind_assoc,pure_bind]
  refine bind_congr fun k => bind_congr fun v => bind_congr fun n => ?_
  rw [C.secondLaw e cyclic M pack digest tape _ (C.issuedValid e base M lo hi k v)]
  simp only [map_bind,map_pure]

theorem honestAccepts :
    Pr{let z ← (X).onlineOriginal J A}[(X).Accepted (binds (fun n => (pack n).val)) z ∧ z.2.1 = [M]] = 1 := by
  rw [C.issuedLaw e base cyclic M pack digest tape adm lo hi]
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨k,_,v,_,n,_,r,_,rfl⟩ := hz
  have good := C.issuedValid e base M lo hi k v
  refine ⟨⟨C.passes _ (pack n) digest tape e cyclic good r.1,rfl,?_⟩,rfl⟩
  exact (C.nonce e (fun n => (pack n).val) _ n).mpr rfl

end DeviceBinding.PSDate.Config
