-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyPoints

/-! Fresh holder, validity and DATE transcripts. Simulation keeps the
three unreduced words. The public query addresses will be obtained by
the verifier's own first-message functions. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

abbrev Mask := Fin 6 → BLSScalar

structure CoreView where
  holder : HolderProof BLSScalar
  validity : Proof BLSScalar
  holderWord : FieldWord
  validityWord : FieldWord

structure Extended where
  packet : Packet
  holderWord : FieldWord
  validityWord : FieldWord
  dateWord : FieldWord

def coreAnswer (sk : BLSScalar) (z : Mask) (mask : Mask) (holderMask : BLSScalar)
    (a b : FieldWord) : CoreView :=
  ⟨honestHolder sk holderMask (scalarAnswer a),honestProof z mask (scalarAnswer b),a,b⟩

def coreReal (sk : BLSScalar) (z : Mask) : ProbComp CoreView := do
  let mask ← $ᵗ Mask
  let holderMask ← $ᵗ BLSScalar
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  pure (coreAnswer sk z mask holderMask a b)

def corePublic (a b : FieldWord) (v : Mask) (h : BLSScalar) : CoreView :=
  ⟨⟨scalarAnswer a,h⟩,⟨scalarAnswer b,v⟩,a,b⟩

def coreSim : ProbComp CoreView := do
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  let v ← $ᵗ Mask
  let h ← $ᵗ BLSScalar
  pure (corePublic a b v h)

theorem shifted (sk : BLSScalar) (z : Mask) (a b : FieldWord) :
    (do
      let mask ← $ᵗ Mask
      let holderMask ← $ᵗ BLSScalar
      pure (coreAnswer sk z mask holderMask a b)) =ᵈ (do
      let v ← $ᵗ Mask
      let h ← $ᵗ BLSScalar
      pure (corePublic a b v h)) := by
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addRight (scalarAnswer b • z))
    (fun v => do
      let h ← $ᵗ BLSScalar
      pure (corePublic a b v h)))
  apply EvalDistEq.bind_right
  intro mask
  exact PS.uniform_bind (Equiv.addRight (scalarAnswer a * sk))
    (fun h => pure (corePublic a b (mask + scalarAnswer b • z) h))

private theorem reorder {A B C D Ω : Type} (a : ProbComp A) (b : ProbComp B)
    (c : ProbComp C) (d : ProbComp D) (f : A → B → C → D → ProbComp Ω) :
    (do let i ← a; let j ← b; let k ← c; let l ← d; f i j k l) =ᵈ
      (do let k ← c; let l ← d; let i ← a; let j ← b; f i j k l) := by
  let x := do let i ← a; let j ← b; pure (i,j)
  let y := do let k ← c; let l ← d; pure (k,l)
  have e := EvalDistEq.bind_bind_swap x y (fun s t => f s.1 s.2 t.1 t.2)
  simpa only [x,y,bind_assoc,pure_bind] using e

theorem core_law (sk : BLSScalar) (z : Mask) :
    coreReal sk z =ᵈ coreSim := by
  refine (reorder ($ᵗ Mask) ($ᵗ BLSScalar) ($ᵗ FieldWord) ($ᵗ FieldWord)
    (fun m h a b => pure (coreAnswer sk z m h a b))).trans ?_
  exact EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b => shifted sk z a b

def assemble (v : Points) (c : CoreView) (z : TaggedDate.View) : Extended :=
  ⟨⟨v,c.holder,c.validity,z.1⟩,c.holderWord,c.validityWord,z.2⟩

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (rho : BLSScalar) (t : Coins)

local notation "V" => walletPoints p n w t rho
local notation "Date" => Front.dateView (front p d n hash V)

def answer (mask : Mask) (holderMask : BLSScalar) (board : Tape d) (a b c : FieldWord) :
    Extended :=
  assemble V (coreAnswer (w.holder + t.shift) (secrets w t rho) mask holderMask a b)
    (produce d p.pg Date cyclic (w.value,rho) board c,c)

def fresh : ProbComp Extended := do
  let mask ← $ᵗ Mask
  let holderMask ← $ᵗ BLSScalar
  let board ← $ᵗ Tape d
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  let c ← $ᵗ FieldWord
  pure (answer p d n hash cyclic w rho t mask holderMask board a b c)

def atPoints (v : Points) : ProbComp Extended := do
  let z ← coreSim
  let r ← PSDate.Privacy.dateSimulator d p.pg (front p d n hash v).dateView cyclic
  pure (assemble v z r)

theorem factor :
    fresh p d n hash cyclic w rho t =ᵈ (do
      let z ← coreReal (w.holder + t.shift) (secrets w t rho)
      let r ← (TaggedDate.role d p.pg Date cyclic (w.value,rho) Address.date).fresh
      pure (assemble V z r)) := by
  simp only [fresh,coreReal,Tagged.Role.fresh,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun mask => ?_
  refine EvalDistEq.bind_right _ fun h => ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.bind_right _ fun a => ?_
  exact EvalDistEq.bind_bind_swap ($ᵗ Tape d) ($ᵗ FieldWord) (fun board b => do
    let c ← $ᵗ FieldWord
    pure (answer p d n hash cyclic w rho t mask h board a b c))

theorem fresh_law (lower : d.lo ≤ w.value.val) (upper : w.value.val ≤ d.hi) :
    fresh p d n hash cyclic w rho t =ᵈ atPoints p d n hash cyclic V := by
  have rel := dateWitness_related d p.pg Date cyclic (w.value,rho) rfl lower upper
  have date := TaggedDate.simulation d p.pg Date cyclic (w.value,rho) Address.date rel
  refine (factor p d n hash cyclic w rho t).trans ?_
  exact (core_law _ _).bind fun z => date.bind_left (fun r => pure (assemble V z r))

end DeviceBinding.SharpDate.Privacy
