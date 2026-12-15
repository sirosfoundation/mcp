-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.PSDateOriginal
import DeviceBinding.PSDateTable

/-! # The wallet simulation applies to the actual issuing experiment

Project away the sampled secret and the raw successful log. Retain the
public key, nonce, packet, queried addresses and both verifier replies.
The projected table is exact because phase one made no hash query and
the two first reads have distinct tags. -/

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


local notation "Transcript" => View GT L N D Msg

omit [SampleableType Nonce] [AddCommGroup GT] [Module BLSScalar GT] in
theorem collect_fresh (keys : Fin 2 → Address GT L N D) (hne : keys 1 ≠ keys 0) :
    (simulateQ roImpl (WordReader.collect (R := FieldWord) keys)).run (fun _ => none) =
      (do
        let a ← $ᵗ FieldWord
        let b ← $ᵗ FieldWord
        pure (words a b,Function.update (Function.update (fun _ => none)
          (keys 0) (some a)) (keys 1) (some b))) := by
  rw [WordReader.steps]
  simp only [seqFin,StateT.run_bind,StateT.run_pure,pure_bind]
  rw [fresh_step _ _ rfl]
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro a
  have fresh : Function.update (fun _ => none) (keys 0) (some a) (keys 1) = none :=
    Function.update_of_ne hne _ _
  rw [show (0 : Fin 1).succ = (1 : Fin 2) from rfl, fresh_step _ _ fresh]
  simp only [bind_assoc,pure_bind]
  apply bind_congr
  intro b
  apply congrArg pure
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> rfl

abbrev IssuedView (GT : Type) (L N D : ℕ) (Msg Nonce : Type) :=
  PS.Public BlsG2 L × Nonce × (Fin 2 → FieldWord) ×
    View GT L N D Msg × Table GT L N D

def presentView (pk : PS.Public BlsG2 L) (n : Nonce)
    (v : Transcript × Table GT L N D) : IssuedView GT L N D Msg Nonce :=
  (pk,n,v.1.1.2,v)

noncomputable def observe (z : PS.Secret BLSScalar L × List (Fin L → Msg) × Nonce ×
    BbsDate.Decorated (Packet L N D Msg) × (Fin 2 → FieldWord)) : IssuedView GT L N D Msg Nonce :=
  let v := C.display e z.2.2.2.1
  (PS.publicKey C.base z.1,z.2.2.1,z.2.2.2.2,v,store (fun _ => none) v)

include adm lo hi in
theorem fixed_issuer_view :
    C.observe e <$> (X).onlineOriginal J A =
      (do
        let k ← (J).keyGen
        let v ← (J).draw k
        let n ← $ᵗ Nonce
        let w := C.issuedHolder base M k v
        presentView w.key n <$>
          C.readPacket e cyclic w (pack n) digest (fun _ => none) tape) := by
  rw [C.issuedLaw e base cyclic M pack digest tape adm lo hi]
  erw [map_bind]
  apply bind_congr
  intro k
  erw [map_bind]
  apply bind_congr
  intro v
  erw [map_bind]
  apply bind_congr
  intro n
  let w := C.issuedHolder base M k v
  have ok : C.Valid w e := C.issuedValid e base M lo hi k v
  have h := C.distinct_queries e cyclic w (pack n) digest tape
  dsimp only
  erw [map_bind,collect_fresh _ h,C.readPacket_fresh e cyclic w (pack n) digest (fun _ => none) tape rfl rfl]
  simp only [bind_assoc,pure_bind,map_bind,map_pure]
  apply bind_congr
  intro a
  apply bind_congr
  intro b
  have eq : C.display e (C.answer w (pack n) digest tape cyclic (words a b)) =
      (C.answer w (pack n) digest tape cyclic (words a b),
        C.queries w (pack n) digest tape e cyclic) :=
    Prod.ext rfl (funext (C.readback w (pack n) digest tape e cyclic ok (words a b)))
  erw [map_pure]
  unfold observe
  erw [eq]
  rfl

end DeviceBinding.PSDate.Config
