-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSDatePmClient

/-! # Retained issued original for the three-slot PS wallet

The input restrictions concern the raw record, points and interval.
The actual signature and its validity come from the online signer.
The only remaining test on the wallet tape is the PM mask test. -/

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


local notation "A" => C.issueAndPresent e cyclic M pack digest tape
structure Ready : Prop where
  admits : C.admits M
  lo : C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val
  hi : (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi
  count : 1 ≤ k
  op : C.pm.scopePoint ≠ 0
  bp : C.pm.basePoint ≠ 0
  nz : C.polynomial (C.encode ∘ M) ≠ 0
  diff : C.polynomial (C.encode ∘ M) ≠ C.pm.basePoint

variable (ok : C.Ready M)
include ok

theorem issuedValid (sk : PS.Secret BLSScalar L) (v : BLSScalarˣ) :
    C.Valid e (C.toConfig.issuedHolder base M sk v) :=
  ⟨C.toConfig.issuedValid e base M ok.lo ok.hi sk v,ok.admits,
    ok.count,ok.op,ok.bp,ok.nz,ok.diff⟩

variable [DecidableEq (Address GT L N D)] [SampleableType Nonce] (good : C.keep tape.mask = true)
include good

theorem issuedLaw :
    (X).onlineOriginal J A =
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        let n ← $ᵗ Nonce
        let w := C.toConfig.issuedHolder base M k v
        let z ← (simulateQ roImpl (WordReader.collect (R := FieldWord)
          (C.queries e w (pack n) digest tape cyclic))).run (fun _ => none)
        pure (k,[M],n,C.answer w (pack n) digest tape cyclic z.1,z.1)) := by
  unfold Pair.onlineOriginal
  rw [C.issuedStart e base cyclic M pack digest tape ok.admits]
  simp only [bind_assoc,pure_bind]
  refine bind_congr fun k => bind_congr fun v => bind_congr fun n => ?_
  rw [C.secondLaw e cyclic M pack digest tape good _ (C.issuedValid e base M ok k v)]
  simp only [map_bind,map_pure]

theorem honestAccepts :
    Pr{let z ← (X).onlineOriginal J A}[(X).Accepted (C.binds (fun n => (pack n).val)) z ∧ z.2.1 = [M]] = 1 := by
  rw [C.issuedLaw e base cyclic M pack digest tape ok good]
  apply prEvent_eq_one_of_forall_mem_support
  intro z hz
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
  obtain ⟨k,_,v,_,n,_,r,_,rfl⟩ := hz
  have valid := C.issuedValid e base M ok k v
  refine ⟨⟨C.passes e _ (pack n) digest tape cyclic valid good r.1,rfl,?_⟩,rfl⟩
  exact (C.nonce e (fun n => (pack n).val) _ n).mpr rfl

end DeviceBinding.PSDatePm.Config
