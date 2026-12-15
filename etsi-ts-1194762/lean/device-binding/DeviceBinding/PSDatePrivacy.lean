-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDateWallet
import DeviceBinding.PSDatePrivacySlot

/-! # Exact simulation of the PS and DATE presentation

One run, empty logical table, two tagged addresses. Use the actual
compact statements and proof types. The simulator samples one vector
of dummy commitments from public parameters and uses that vector in
both components. Inputs are the issuer public key, raw disclosures,
request nonce, public digest and public registration. The simulation
takes no prior signature, issuer exponent or private opening.

The proof uses uniform scalar tapes, a nonzero signature rerandomizer
and independent uniform FieldWord replies. It says nothing about a
concrete random number generator or realization of the address space
by a single untagged hash. -/

namespace DeviceBinding.PSDate.Config

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.G2
open OracleComp OracleSpec

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT : Type} (C : Config L N D Msg)

local notation "Output" => Packet L N D Msg
local notation "Decor" => BbsDate.Decorated Output

structure Public (L D : ℕ) (Msg : Type) where
  key : PS.Public BlsG2 L
  shown : Fin D → Msg
  nonce : PluginNonce
  digest : BindingDigest

def visible (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest) : Public L D Msg :=
  ⟨w.key,w.record ∘ C.rev,nonce,digest⟩

variable (p : Public L D Msg) (v : Fin N → BlsG1)

def statement : Core L N D :=
  ⟨p.key,(C.context,p.digest,p.nonce),C.pos,v,C.rev,C.encode ∘ p.shown⟩

def dateInput : DateRangePortStatement := ⟨v C.date.position,p.digest,p.nonce⟩

def words (a b : FieldWord) : Fin 2 → FieldWord := Fin.cases a (fun _ => b)

def assemble (a : PS.Transcript BLSScalar BlsG1 GT FieldWord L N D)
    (b : Privacy.RawDate × FieldWord) : Decor :=
  (⟨p.key,v,p.shown,p.digest,p.nonce,a.2.2,b.1⟩,words a.2.1 b.2)

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (base : BlsG1)

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def simulateAt : ProbComp Decor := do
  let a ← PS.simulator e C.base C.pg (C.statement p v) ($ᵗ FieldWord) scalarAnswer base
  let b ← Privacy.dateSimulator C.date C.pg (C.dateInput p v) cyclic
  pure (assemble p v a b)

noncomputable def simulate : ProbComp Decor := do
  let r ← $ᵗ (Fin N → BLSScalar)
  C.simulateAt p (fun i => r i • C.pg.Y1) e cyclic base

variable (w : Holder L Msg) (nonce : PluginNonce) (digest : BindingDigest)
    (r : Fin N → BLSScalar)

def dateOpening := (C.fullVector w (C.pos C.date.position),r C.date.position)

def vector := PS.commitments C.pg C.pos (C.fullVector w) r

local notation "P" => C.visible w nonce digest
local notation "V" => C.vector w r

noncomputable def components : ProbComp Decor := do
  let a ← PS.real e C.base C.pg (C.statement P V) ($ᵗ FieldWord) scalarAnswer
    w.signature (C.fullVector w) r
  let b ← Privacy.date C.date C.pg (C.dateInput P V) cyclic (C.dateOpening w r)
  pure (assemble P V a b)

theorem at_opening (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) :
    C.components e cyclic w nonce digest r =ᵈ C.simulateAt P V e cyclic base := by
  have auth : PS.Admitted e C.base C.pg (C.statement P V) w.signature (C.fullVector w) r :=
    ⟨ok.issued,rfl,rfl⟩
  have first := PS.fresh_query e C.base C.pg (C.statement P V) ($ᵗ FieldWord) scalarAnswer
    base gen auth
  have valid := dateWitness_related C.date C.pg (C.dateInput P V) cyclic
    (C.dateOpening w r) rfl ok.lower ok.upper
  have second := Privacy.date_law C.date C.pg (C.dateInput P V) cyclic (C.dateOpening w r) valid
  refine (first.bind_left (fun a => do
    let b ← Privacy.date C.date C.pg (C.dateInput P V) cyclic (C.dateOpening w r)
    pure (assemble P V a b))).trans ?_
  exact EvalDistEq.bind_right _ fun a => second.bind_left fun b => pure (assemble P V a b)

include cyclic in
theorem commitment_law :
    C.vector w <$> ($ᵗ (Fin N → BLSScalar)) =ᵈ
      (fun r : Fin N → BLSScalar => fun i => r i • C.pg.Y1) <$> ($ᵗ (Fin N → BLSScalar)) := by
  let a : Fin N → BLSScalar :=
    fun i => (Equiv.ofBijective _ cyclic).symm (C.fullVector w (C.pos i) • C.pg.Y0)
  have shifts : C.vector w = (fun r : Fin N → BLSScalar => fun i => r i • C.pg.Y1) ∘
      (Equiv.addLeft a) := by
    funext r i
    have H : a i • C.pg.Y1 = C.fullVector w (C.pos i) • C.pg.Y0 :=
      (Equiv.ofBijective _ cyclic).apply_symm_apply _
    exact (congrArg (· + r i • C.pg.Y1) H.symm).trans (add_smul _ _ _).symm
  have law := (SampleableType.map_uniformSample_evalDistEq_of_bijective
    (Equiv.addLeft a).bijective).map (fun r : Fin N → BLSScalar => fun i => r i • C.pg.Y1)
  rw [Functor.map_map] at law
  rw [shifts]
  exact law


/-- Sample the entire witness-independent tape before drawing either
oracle reply. Both addresses are already determined by this tape. -/
noncomputable def tapes : ProbComp C.Tape := do
  let op ← $ᵗ (Fin N → BLSScalar)
  let a ← $ᵗ BLSScalarˣ
  let t ← $ᵗ BLSScalar
  let mask ← $ᵗ (PS.Secrets BLSScalar L N)
  let d ← $ᵗ Privacy.Board C.date
  pure ⟨op,a,t,mask,d⟩

noncomputable def freshPacket : ProbComp Decor := do
  let t ← C.tapes
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  pure (C.answer w nonce digest t cyclic (words a b))

theorem packet_law :
    C.freshPacket cyclic w nonce digest =ᵈ
      ($ᵗ (Fin N → BLSScalar) >>= C.components e cyclic w nonce digest) := by
  unfold components PS.real Privacy.date
  simp only [freshPacket,tapes,bind_assoc,pure_bind]
  apply EvalDistEq.bind_right
  intro op
  apply EvalDistEq.bind_right
  intro a
  apply EvalDistEq.bind_right
  intro t
  apply EvalDistEq.bind_right
  intro mask
  exact EvalDistEq.bind_bind_swap ($ᵗ Privacy.Board C.date) ($ᵗ FieldWord)
    fun d ha => do
      let hb ← $ᵗ FieldWord
      pure (C.answer w nonce digest ⟨op,a,t,mask,d⟩ cyclic (words ha hb))

theorem packet_simulation (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) :
    C.freshPacket cyclic w nonce digest =ᵈ C.simulate P e cyclic base := by
  refine (C.packet_law e cyclic w nonce digest).trans ?_
  have equality := (C.commitment_law cyclic w).bind_left
    (fun z => C.simulateAt P z e cyclic base)
  rw [bind_map_left,bind_map_left] at equality
  refine EvalDistEq.trans ?_ equality
  exact EvalDistEq.bind_right _ fun u => C.at_opening e cyclic base w nonce digest u gen ok


abbrev View (GT : Type) (L N D : ℕ) (Msg : Type) :=
  BbsDate.Decorated (Packet L N D Msg) × (Fin 2 → Address GT L N D)

/-- The prover chooses both logical addresses before consuming any
replies. The two words in the decorated packet and these two distinct
addresses give all entries of the initially empty table. -/
noncomputable def play : ProbComp (View GT L N D Msg) := do
  let t ← C.tapes
  let addr := C.queries w nonce digest t e cyclic
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  pure (C.answer w nonce digest t cyclic (words a b),addr)

noncomputable def display (o : Decor) : View GT L N D Msg :=
  (o,fun i => (C.setting e).hashOf i o)

noncomputable def simulator : ProbComp (View GT L N D Msg) :=
  C.display e <$> C.simulate p e cyclic base

theorem play_law (ok : C.Valid w e) :
    C.play e cyclic w nonce digest = C.display e <$> C.freshPacket cyclic w nonce digest := by
  simp only [play,freshPacket,map_bind,map_pure]
  congr 1
  funext t
  congr 1
  funext a
  congr 1
  funext b
  exact congrArg (fun y => (pure (C.answer w nonce digest t cyclic (words a b),y) : ProbComp _))
    (funext fun i => (C.readback w nonce digest t e cyclic ok (words a b) i).symm)

theorem privacy (gen : Function.Surjective fun a : BLSScalar => a • base)
    (ok : C.Valid w e) :
    C.play e cyclic w nonce digest =ᵈ C.simulator P e cyclic base := by
  rw [C.play_law e cyclic w nonce digest ok]
  exact (C.packet_simulation e cyclic base w nonce digest gen ok).map (C.display e)

include base in
theorem twoCredentials (gen : Function.Surjective fun a : BLSScalar => a • base)
    (w' : Holder L Msg) (ok : C.Valid w e) (ok' : C.Valid w' e)
    (key : w.key = w'.key) (same : ∀ i, w.record (C.rev i) = w'.record (C.rev i)) :
    C.play e cyclic w nonce digest =ᵈ C.play e cyclic w' nonce digest := by
  have E : P = C.visible w' nonce digest := by
    unfold visible
    rw [key,show w.record ∘ C.rev = w'.record ∘ C.rev from funext same]
  refine (C.privacy e cyclic base w nonce digest gen ok).trans ?_
  rw [E]
  exact (C.privacy e cyclic base w' nonce digest gen ok').symm

end DeviceBinding.PSDate.Config
