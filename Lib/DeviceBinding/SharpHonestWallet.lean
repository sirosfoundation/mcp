-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateWallet
import DeviceBinding.PSDateTable

/-! Independent ideal tapes and the exact typed wallet. The identity
checks occur before any read. The three roles use disjoint constructors
of one logical address space and a single lazy cache. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential.BbsSharp OracleComp OracleSpec

structure Draw (d : Request) where
  t : Coins
  rho : BLSScalar
  tape : Tape d

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def draws (d : Request) : ProbComp (Draw d) := do
  let rho ← $ᵗ BLSScalar
  let shift ← $ᵗ BLSScalar
  let r₁ ← $ᵗ BLSScalarˣ
  let r₂ ← $ᵗ BLSScalarˣ
  let mask ← $ᵗ (Fin 6 → BLSScalar)
  let holderMask ← $ᵗ BLSScalar
  let tape ← $ᵗ PSDate.Privacy.Board d
  pure ⟨⟨r₁,r₂,shift,mask,holderMask⟩,rho,tape⟩

def keep (p : Parameters) (w : Credential) (t : Coins) (rho : BLSScalar) : Bool :=
  decide ((w.holder + t.shift) • p.holderBase ≠ 0 ∧
    w.value • p.pg.Y0 + rho • p.pg.Y1 ≠ 0)

abbrev Table := Cache Address FieldWord
abbrev Result := Option Packet × Table

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (r : Draw d)

def queries : Fin 3 → Address :=
  let v := walletPoints p n w r.t r.rho
  let f := front p d n hash v
  ![.holder f (r.t.holderMask • p.holderBase),
    .validity f (representation f.statement r.t.mask),
    .date (dateKey d p.pg f.dateView cyclic (w.value,r.rho) r.tape)]

def answer (a b c : FieldWord) : Packet :=
  let v := walletPoints p n w r.t r.rho
  let f := front p d n hash v
  ⟨v,honestHolder (w.holder + r.t.shift) r.t.holderMask (scalarAnswer a),
    honestProof (secrets w r.t r.rho) r.t.mask (scalarAnswer b),
    produce d p.pg f.dateView cyclic (w.value,r.rho) r.tape c⟩

local notation "Q" => queries p d n hash cyclic w r
local notation "A" => answer p d n hash cyclic w r

theorem answer_wallet (H : Address → FieldWord) :
    A (H (Q 0)) (H (Q 1)) (H (Q 2)) =
      wallet p d n hash H cyclic w r.t r.rho r.tape := rfl

theorem distinct_queries : Q 1 ≠ Q 0 ∧ Q 2 ≠ Q 0 ∧ Q 2 ≠ Q 1 := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h

variable [DecidableEq Address]

def readPacket (start : Table) (r : Draw d) : ProbComp Result :=
  if keep p w r.t r.rho then do
    let addr := queries p d n hash cyclic w r
    let (a,t₁) ← (roStep (addr 0)).run start
    let (b,t₂) ← (roStep (addr 1)).run t₁
    let (c,t₃) ← (roStep (addr 2)).run t₂
    pure (some (answer p d n hash cyclic w r a b c),t₃)
  else pure (none,start)

noncomputable def threeRead (start : Table) : ProbComp Result :=
  draws d >>= readPacket p d n hash cyclic w start

end DeviceBinding.SharpDate.Honest
