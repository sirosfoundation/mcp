-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateSelectedClient
import DeviceBinding.PSDateIssuerPrivacy

/-! # The complete view from the sampled PS issuer in the DATE game

Keep the issuer public key and nonce, both actual verifier replies,
the full decorated packet, its two addresses and the final table.
Phase one makes no hash call. The initial table is empty. The proof
reconstructs that table from the observed answers only after proving
the exact repeated-read law. It then uses public preparation at the
actual key, with the commitment-dependent digest. -/

namespace DeviceBinding.DateComparison.ByIssuer
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal
open PSDate.Config (release store words collect_fresh)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT Nonce : Type}
  (C : PSDate.Config L N D Msg) (context : PS.Public BlsG2 L → Octets)
  [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (base : {b : BlsG1 // b ≠ 0})
  (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
  (M : Fin L → Msg) (pack : Nonce → PluginNonce)
  (d : PSDate.Config.Recipe L N) (t : C.Tape)

local notation "Output" => PSDate.Packet L N D Msg
local notation "Decor" => BbsDate.Decorated Output
local notation "Addr" => PSDate.Address GT L N D
local notation "X" => pair C context e
local notation "J" => C.signer e base
local notation "A" => client C context e cyclic M pack d t

abbrev Observation (GT : Type) (L N D : ℕ) (Msg Nonce : Type) :=
  PS.Public BlsG2 L × Nonce × Option (Fin 2 → FieldWord) × PSDate.Config.Result GT L N D Msg

def display (pk : PS.Public BlsG2 L) (n : Nonce) (z : PSDate.Config.Result GT L N D Msg) :
    Observation GT L N D Msg Nonce :=
  (pk,n,z.1.map (fun v => v.1.2),z)

variable [DecidableEq (PSDate.Address GT L N D)]

noncomputable def observe (z : PS.Secret BLSScalar L × List (Fin L → Msg) × Nonce ×
    Decor × (Fin 2 → FieldWord)) : Observation GT L N D Msg Nonce :=
  let v := (install C context z.2.2.2.1.1.issuer).display e z.2.2.2.1
  (PS.publicKey C.base z.1,z.2.2.1,some z.2.2.2.2,some v,store (fun _ => none) v)

variable [SampleableType Nonce] (adm : C.admits M)
    (lo : C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val)
    (hi : (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi)

include adm lo hi in
theorem fixed :
    observe C context e <$> (X).onlineOriginal J A = (do
      let k ← (J).keyGen
      let v ← (J).draw k
      let n ← $ᵗ Nonce
      let w := C.issuedHolder base M k v
      let B := install C context w.key
      let h := digest C context pack d t w n
      (display w.key n ∘ release) <$> B.readPacket e cyclic w (pack n) h (fun _ => none)
        (opened C context t w.key)) := by
  have signed : (X).onlineStart J A = (do
      let k ← (J).keyGen
      let v ← (J).draw k
      pure (k,C.issuedHolder base M k v,(fun _ => none),[M])) :=
    C.issuedStart e base cyclic M pack 0 t adm
  unfold Pair.onlineOriginal
  rw [signed]
  simp only [bind_assoc,pure_bind]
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
  let B := install C context w.key
  let h := digest C context pack d t w n
  let u := opened C context t w.key
  have ok := C.issuedValid e base M lo hi k v
  have fresh := B.distinct_queries e cyclic w (pack n) h u
  rw [second C context e cyclic M pack d t w n ok]
  erw [collect_fresh _ fresh,B.readPacket_fresh e cyclic w (pack n) h (fun _ => none) u rfl rfl]
  simp only [map_bind,bind_assoc,pure_bind,map_pure]
  erw [map_bind]
  apply bind_congr
  intro a
  erw [map_bind]
  apply bind_congr
  intro b
  erw [map_pure]
  have eq : B.display e (B.answer w (pack n) h u cyclic (words a b)) =
      (B.answer w (pack n) h u cyclic (words a b),B.queries w (pack n) h u e cyclic) :=
    Prod.ext rfl (funext (B.readback w (pack n) h u e cyclic
      ⟨ok.issued,ok.lower,ok.upper⟩ (words a b)))
  unfold observe
  erw [eq]
  rfl

noncomputable def observed : ProbComp (Observation GT L N D Msg Nonce) := do
  let t ← C.tapes
  observe C context e <$> (X).onlineOriginal J (client C context e cyclic M pack d t)

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSDate.Address GT L N D)]
    [SampleableType Nonce] in
theorem tapes (pk : PS.Public BlsG2 L) :
    (fun v => opened C context v pk) <$> C.tapes = (install C context pk).tapes := by
  simp only [PSDate.Config.tapes,map_bind,map_pure]
  rfl

include adm lo hi in
theorem wallet_law :
    observed C context e base cyclic M pack d =ᵈ (do
      let k ← (J).keyGen
      let v ← (J).draw k
      let n ← $ᵗ Nonce
      let w := C.issuedHolder base M k v
      display w.key n <$> (install C context w.key).rebuilt e cyclic w (pack n) d
        (fun _ => none)) := by
  unfold observed
  simp_rw [fixed C context e base cyclic M pack d _ adm lo hi]
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun k => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun v => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun n => ?_
  let w := C.issuedHolder base M k v
  let B := install C context w.key
  let f := fun u : B.Tape => B.readPacket e cyclic w (pack n)
    (d w.key B.context (pack n) (B.vector w u.opening)) (fun _ => none) u
  have move {R AA G Y Z : Type} (p : ProbComp R) (q : ProbComp AA)
      (g : R → AA) (f : AA → ProbComp G) (r : G → Y) (v : Y → Z)
      (ht : g <$> p = q) :
      (p >>= fun t => (v ∘ r) <$> f (g t)) =ᵈ (v <$> (r <$> (q >>= f))) := by
    rw [← ht,bind_map_left,map_bind,map_bind]
    simp only [Functor.map_map]
    exact EvalDistEq.rfl
  exact move C.tapes B.tapes (fun t => opened C context t w.key)
    f release (display w.key n) (tapes C context w.key)

noncomputable def simulator (shown : Fin D → Msg) : ProbComp (Observation GT L N D Msg Nonce) := do
  let pk ← C.publicKeys
  let n ← $ᵗ Nonce
  display pk n <$> (install C context pk).rebuildSim e cyclic (pack n) d base.val
    (fun _ => none) pk shown

include adm lo hi in
theorem exact_view (gen : Function.Surjective fun a : BLSScalar => a • base.val) :
    observed C context e base cyclic M pack d =ᵈ
      simulator C context e base cyclic pack d (M ∘ C.rev) := by
  refine (wallet_law C context e base cyclic M pack d adm lo hi).trans ?_
  rw [simulator,PSDate.Config.publicKeys,bind_map_left]
  refine EvalDistEq.bind_right _ fun k => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ((J).draw k) _)
  refine EvalDistEq.bind_right _ fun v => ?_
  refine EvalDistEq.bind_right _ fun n => ?_
  let w := C.issuedHolder base M k v
  let B := install C context w.key
  have ok := C.issuedValid e base M lo hi k v
  have h := B.rebuilt_privacy e cyclic w (pack n) d base.val (fun _ => none) gen
    ⟨ok.issued,ok.lower,ok.upper⟩ ∅ (fun _ _ _ h => nomatch h)
  simp only [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div] at h
  exact (Session.eq_of_zero h).map (display w.key n)

end DeviceBinding.DateComparison.ByIssuer
