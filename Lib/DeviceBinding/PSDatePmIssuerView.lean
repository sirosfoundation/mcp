-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmDirectLive

/-! # Visible projection of one actual PS issuer trial

Expose the public key and nonce even when the wallet stops. The cache
is the one after the wallet's actual reads. A stopped client makes no
such reads. The total game's dummy answer and the scorer's internal
lookups on that answer are not presentation data. -/

namespace DeviceBinding.PSDatePm.Config
open PSDate (Holder)
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 420000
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

omit [SampleableType Nonce] [AddCommGroup GT] [Module BLSScalar GT] in
theorem three_fresh (keys : Fin 3 → Address GT L N D)
    (hne : keys 1 ≠ keys 0 ∧ keys 2 ≠ keys 0 ∧ keys 2 ≠ keys 1) :
    (simulateQ roImpl (WordReader.collect (R := FieldWord) keys)).run (fun _ => none) =
      (do
        let a ← $ᵗ FieldWord
        let b ← $ᵗ FieldWord
        let c ← $ᵗ FieldWord
        pure (words a b c,Function.update (Function.update (Function.update (fun _ => none)
          (keys 0) (some a)) (keys 1) (some b)) (keys 2) (some c))) := by
  rw [WordReader.steps]
  simp only [seqFin,StateT.run_bind,StateT.run_pure,pure_bind]
  rw [fresh_step _ _ rfl]
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro a
  rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
    fresh_step _ _ (Function.update_of_ne hne.1 _ _)]
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro b
  rw [show (0 : Fin 1).succ.succ = (2 : Fin 3) from rfl,
    fresh_step _ _ ((Function.update_of_ne hne.2.2 _ _).trans
      (Function.update_of_ne hne.2.1 _ _))]
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro c
  apply congrArg pure
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> rfl

abbrev IssuedView (GT : Type) (L N D k : ℕ) (Msg Nonce : Type) :=
  PS.Public BlsG2 L × Nonce × Option (View GT L N D k Msg) × Table GT L N D

def presentView (pk : PS.Public BlsG2 L) (n : Nonce)
    (v : Option Transcript × Cache₃) : IssuedView GT L N D k Msg Nonce :=
  (pk,n,v)

noncomputable def observe (z : PS.Secret BLSScalar L × List (Fin L → Msg) × Nonce ×
    Family.Decorated 2 (Packet L N D k Msg) × (Fin 3 → FieldWord)) :
    IssuedView GT L N D k Msg Nonce :=
  presentView (PS.publicKey C.base z.1) z.2.2.1
    (completeView (fun _ => none) (if C.keep tape.mask then some (C.display e z.2.2.2.1) else none))

omit [SampleableType Nonce] in
theorem show_response (sk : PS.Secret BLSScalar L) (n : Nonce) (w : Holder L Msg)
    (key : PS.publicKey C.base sk = w.key)
    (valid : C.Valid e w) (good : C.keep tape.mask = true) :
    (C.observe e tape <$> (do
      let z ← (simulateQ roImpl (WordReader.collect (R := FieldWord)
        (C.queries e w (pack n) digest tape cyclic))).run (fun _ => none)
      pure (sk,[M],n,C.answer w (pack n) digest tape cyclic z.1,z.1))) =ᵈ
      presentView w.key n <$>
        C.readPacket e w (pack n) digest cyclic (fun _ => none) tape := by
  have h := C.distinct_queries e w (pack n) digest cyclic tape
  rw [three_fresh _ h]
  refine EvalDistEq.trans ?_ ((C.readPacket_fresh e w (pack n) digest cyclic (fun _ => none)
    tape (fun _ => rfl)).symm.map (presentView w.key n))
  simp only [fresh,map_bind,map_pure,bind_assoc,pure_bind,ite_eq_left good]
  refine EvalDistEq.bind_right _ fun a => ?_
  refine EvalDistEq.bind_right _ fun b => ?_
  refine EvalDistEq.bind_right _ fun c => ?_
  have eq : C.display e (C.answer w (pack n) digest tape cyclic (words a b c)) =
      (C.answer w (pack n) digest tape cyclic (words a b c),
        C.queries e w (pack n) digest tape cyclic) :=
    Prod.ext rfl (funext (C.readback e w (pack n) digest tape cyclic valid (words a b c)))
  simp only [observe,ite_eq_left good,eq,key]
  exact EvalDistEq.rfl

theorem fixed_issuer_view (ok : C.Ready M) (good : C.keep tape.mask = true) :
    C.observe e tape <$> (X).onlineOriginal J A =ᵈ
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        let n ← $ᵗ Nonce
        let w := C.toConfig.issuedHolder base M k v
        presentView w.key n <$>
          C.readPacket e w (pack n) digest cyclic (fun _ => none) tape) := by
  rw [C.issuedLaw e base cyclic M pack digest tape ok good]
  erw [map_bind]
  refine EvalDistEq.bind_right _ fun sk => ?_
  erw [map_bind]
  refine EvalDistEq.bind_right _ fun v => ?_
  erw [map_bind]
  refine EvalDistEq.bind_right _ fun n => ?_
  exact C.show_response e cyclic M pack digest tape sk n _ rfl (C.issuedValid e base M ok sk v) good

end DeviceBinding.PSDatePm.Config
