-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G2ScalarSlots
import Socket.Credential.BbsSharpHolder
import Socket.Credential.PSSimulation

/-! Mask privacy of the two vector-core responses. Conditioning on
both unreduced oracle words permits any public packing of the
responses. No uniformity of the effective scalar challenges is used. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {V Ω : Type} [AddCommGroup V] [SMul BLSScalar V] [SampleableType V]
    (pack : HolderProof BLSScalar → BLSScalar → V → FieldWord → FieldWord → Ω)
    (sk : BLSScalar) (z : V)

def coreAnswer (mask : V) (holderMask : BLSScalar) (a b : FieldWord) : Ω :=
  pack (honestHolder sk holderMask (scalarAnswer a)) (scalarAnswer b)
    (mask + scalarAnswer b • z) a b

def corePublic (a b : FieldWord) (v : V) (h : BLSScalar) : Ω :=
  pack ⟨scalarAnswer a,h⟩ (scalarAnswer b) v a b

def coreReal : ProbComp Ω := do
  let mask ← $ᵗ V
  let holderMask ← $ᵗ BLSScalar
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  pure (coreAnswer pack sk z mask holderMask a b)

def coreSim : ProbComp Ω := do
  let a ← $ᵗ FieldWord
  let b ← $ᵗ FieldWord
  let v ← $ᵗ V
  let h ← $ᵗ BLSScalar
  pure (corePublic pack a b v h)

theorem shifted (a b : FieldWord) :
    (do
      let mask ← $ᵗ V
      let holderMask ← $ᵗ BLSScalar
      pure (coreAnswer pack sk z mask holderMask a b)) =ᵈ (do
      let v ← $ᵗ V
      let h ← $ᵗ BLSScalar
      pure (corePublic pack a b v h)) := by
  refine EvalDistEq.trans ?_ (PS.uniform_bind (Equiv.addRight (scalarAnswer b • z))
    (fun v => do
      let h ← $ᵗ BLSScalar
      pure (corePublic pack a b v h)))
  apply EvalDistEq.bind_right
  intro mask
  exact PS.uniform_bind (Equiv.addRight (scalarAnswer a * sk))
    (fun h => pure (corePublic pack a b (mask + scalarAnswer b • z) h))

private theorem reorder {A B C D : Type} (a : ProbComp A) (b : ProbComp B)
    (c : ProbComp C) (d : ProbComp D) (f : A → B → C → D → ProbComp Ω) :
    (do let i ← a; let j ← b; let k ← c; let l ← d; f i j k l) =ᵈ
      (do let k ← c; let l ← d; let i ← a; let j ← b; f i j k l) := by
  let x := do let i ← a; let j ← b; pure (i,j)
  let y := do let k ← c; let l ← d; pure (k,l)
  have e := EvalDistEq.bind_bind_swap x y (fun s t => f s.1 s.2 t.1 t.2)
  simpa only [x,y,bind_assoc,pure_bind] using e

theorem core_law : coreReal pack sk z =ᵈ coreSim pack := by
  refine (reorder ($ᵗ V) ($ᵗ BLSScalar) ($ᵗ FieldWord) ($ᵗ FieldWord)
    (fun m h a b => pure (coreAnswer pack sk z m h a b))).trans ?_
  exact EvalDistEq.bind_right _ fun a => EvalDistEq.bind_right _ fun b => shifted pack sk z a b

end DeviceBinding.SharpVec.Privacy
