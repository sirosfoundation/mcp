-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmWallet
import DeviceBinding.PSDatePrivacy

/-! # Joint simulation of PS, DATE and the polynomial pseudonym

The PM response shift is conditional on the same core openings already
used by DATE. The simulator takes the announced pseudonym as public.
No independence between that point and the signed date is needed.
The view contains the packet, three addresses and three replies on
success and a single abort result otherwise. -/

namespace DeviceBinding.PSDatePm

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

namespace Config

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
local notation "Output" => Packet L N D k Msg
local notation "Decor" => Family.Decorated 2 Output
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

open AcceptedTranscript.G2 OracleComp OracleSpec ENNReal
open PSDate (Holder)

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1)) (base : BlsG1)

local notation "PairView" => BbsDate.Decorated (PSDate.Packet L N D Msg)
local notation "Mask" => Pseudonym.Openings BLSScalar k

structure Public (L D : ℕ) (Msg : Type) where
  two : PSDate.Config.Public L D Msg
  nym : BlsG1

def visible : Public L D Msg := ⟨C.toConfig.visible w nonce digest,C.nym w⟩

def join (o : PairView) (z : BlsG1) (c : FieldWord) (response : Mask) : Decor :=
  (⟨o.1,z,scalarAnswer c,response⟩,words (o.2 0) (o.2 1) c)

noncomputable def attach (z : BlsG1) (o : PairView) : ProbComp (Option Decor) := do
  let c ← $ᵗ FieldWord
  let response ← $ᵗ Mask
  let v := join o z c response
  let t := (C.pm.fs C.pg).firstMsg (C.pmView v.1) v.1.pmProof
  pure (if t.2 ≠ 0 then some v else none)

noncomputable def tapes : ProbComp C.Tape := do
  let t ← C.toConfig.tapes
  let m ← $ᵗ Mask
  pure ⟨t,m⟩

def freshAt (t : C.Tape) : ProbComp (Option Decor) := do
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  let c ← $ᵗ FieldWord
  pure (if C.keep t.mask then some (C.answer w nonce digest t cyclic (words a b c)) else none)

noncomputable def freshPacket : ProbComp (Option Decor) :=
  C.tapes >>= C.freshAt w nonce digest cyclic

theorem attach_law (ok : C.Valid e w) (t : C.toConfig.Tape) (a b : FieldWord) :
    (do
      let m ← $ᵗ Mask
      let c ← $ᵗ FieldWord
      pure (if C.keep m then
        some (C.answer w nonce digest ⟨t,m⟩ cyclic (words a b c)) else none)) =ᵈ
      C.attach (C.nym w) (C.toConfig.answer w nonce digest t cyclic
        (PSDate.Config.words a b)) := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right ($ᵗ FieldWord) fun c => ?_
  let b0 := C.toConfig.answer w nonce digest t cyclic (PSDate.Config.words a b)
  let render (u : Mask) : ProbComp (Option Decor) :=
    let v := join b0 (C.nym w) c u
    let x := (C.pm.fs C.pg).firstMsg (C.pmView v.1) v.1.pmProof
    pure (if x.2 ≠ 0 then some v else none)
  let op := C.pmOpening w ⟨t,0⟩
  let s := C.pmStatement w nonce digest ⟨t,0⟩
  have hw := C.validWitness e w nonce digest ⟨t,0⟩ ok
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Pseudonym.responseShift (scalarAnswer c) op).bijective).bind_left render
  rw [bind_map_left] at law
  refine (EvalDistEq.bind_right ($ᵗ Mask) (fun m => ?_)).trans law
  let r := Pseudonym.responseShift (scalarAnswer c) op m
  have first : (C.pm.fs C.pg).firstMsg s (scalarAnswer c,r) =
      Pseudonym.representation C.pg (C.pm.native s) m :=
    Pseudonym.recompute_honest C.pg _ op m hw _
  change (pure (if C.keep m then some (join b0 (C.nym w) c r) else none) : ProbComp _) =ᵈ
    pure (if ((C.pm.fs C.pg).firstMsg s (scalarAnswer c,r)).2 ≠ 0 then
      some (join b0 (C.nym w) c r) else none)
  rw [first]
  simp only [keep,decide_eq_true_eq]
  exact EvalDistEq.rfl

theorem packet_law (ok : C.Valid e w) :
    C.freshPacket w nonce digest cyclic =ᵈ
      (C.toConfig.freshPacket cyclic w nonce digest >>= C.attach (C.nym w)) := by
  simp only [freshPacket,tapes,freshAt,PSDate.Config.freshPacket,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun t => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun a => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  exact EvalDistEq.bind_right _ fun b => C.attach_law e w nonce digest cyclic ok t a b

abbrev View (GT : Type) (L N D k : ℕ) (Msg : Type) :=
  Family.Decorated 2 (Packet L N D k Msg) × (Fin 3 → Address GT L N D)

local notation "V" => View GT L N D k Msg

noncomputable def display (o : Decor) : V :=
  (o,fun i => (C.setting e).hashOf i o)

def fresh (t : C.Tape) : ProbComp (Option V) := do
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  let c ← $ᵗ FieldWord
  pure (if C.keep t.mask then some
    (C.answer w nonce digest t cyclic (words a b c),C.queries e w nonce digest t cyclic)
    else none)

noncomputable def play : ProbComp (Option V) :=
  C.tapes >>= C.fresh e w nonce digest cyclic

noncomputable def simulator (p : Public L D Msg) : ProbComp (Option V) :=
  Option.map (C.display e) <$>
    (C.toConfig.simulate p.two e cyclic base >>= C.attach p.nym)

theorem play_law (ok : C.Valid e w) :
    C.play e w nonce digest cyclic =
      Option.map (C.display e) <$> C.freshPacket w nonce digest cyclic := by
  simp only [play,freshPacket,freshAt,map_bind,map_pure]
  congr 1
  funext t
  unfold fresh
  congr 1
  funext a
  congr 1
  funext b
  congr 1
  funext c
  split
  · exact congrArg (fun q => (pure (some
      (C.answer w nonce digest t cyclic (words a b c),q)) : ProbComp (Option V)))
      (funext fun i => (C.readback e w nonce digest t cyclic ok (words a b c) i).symm)
  · rfl

theorem privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid e w) :
    C.play e w nonce digest cyclic =ᵈ C.simulator e cyclic base (C.visible w nonce digest) := by
  rw [C.play_law e w nonce digest cyclic ok]
  have two := C.toConfig.packet_simulation e cyclic base w nonce digest gen ok.pair
  exact ((C.packet_law e w nonce digest cyclic ok).trans
    (two.bind_left (C.attach (C.nym w)))).map (Option.map (C.display e))

include base in
theorem twoCredentials (gen : Function.Surjective fun a : BLSScalar => a • base)
    (w' : Holder L Msg) (ok : C.Valid e w) (ok' : C.Valid e w')
    (key : w.key = w'.key) (same : ∀ i, w.record (C.rev i) = w'.record (C.rev i))
    (scope : C.nym w = C.nym w') :
    C.play e w nonce digest cyclic =ᵈ C.play e w' nonce digest cyclic := by
  have E : C.visible w nonce digest = C.visible w' nonce digest := by
    unfold visible PSDate.Config.visible
    rw [key,show w.record ∘ C.rev = w'.record ∘ C.rev from funext same,scope]
  refine (C.privacy e w nonce digest cyclic base gen ok).trans ?_
  rw [E]
  exact (C.privacy e w' nonce digest cyclic base gen ok').symm

end Config

end DeviceBinding.PSDatePm
