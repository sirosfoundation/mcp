-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecSign
import DeviceBinding.SharpVecProtocol
import DeviceBinding.PSDateTable

/-! The vector wallet commits in layout order and uses the selected
opening for DATE. Both credential calls include every disclosure and
commitment. Wallet guards precede all three actual cache reads. -/

namespace DeviceBinding.SharpVec.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec OracleComp OracleSpec
open Socket.Credential.BbsSharp (honestHolder)
open SharpDate (dateKey produce readKey)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ}

abbrev Table (L N D : ℕ) := Cache (Address L N D) FieldWord
abbrev Result (L N D : ℕ) := Option (Packet L N D) × Table L N D

variable (p : Config L N D)

structure Setup (x : BLSScalar) : Prop where
  key : p.issuer = x • p.bases.issuerBase
  issuerBase : p.bases.issuerBase ≠ 0
  holderBase : p.bases.holderBase ≠ 0
  distinct : p.bases.issuerBase ≠ p.bases.holderBase
  issuer : x ≠ 0

def selected (m : Fin L → BLSScalar) : BLSScalar := m (p.layout.pos p.date.position)

structure Ready (w : Credential L) (x : BLSScalar) : Prop where
  setup : Setup p x
  issued : Issued p.bases w x
  holder : w.holder ≠ 0
  lower : p.date.lo ≤ (selected p w.value).val
  upper : (selected p w.value).val ≤ p.date.hi

structure Draw where
  t : Coins L N
  rho : Fin N → BLSScalar
  tape : SharpDate.Tape p.date

noncomputable local instance : SampleableType BLSScalarˣ := SampleableType.ofFintype _

noncomputable def draws : ProbComp (Draw p) := do
  let rho ← $ᵗ (Fin N → BLSScalar)
  let shift ← $ᵗ BLSScalar
  let r₁ ← $ᵗ BLSScalarˣ
  let r₂ ← $ᵗ BLSScalarˣ
  let mask ← $ᵗ (Secrets BLSScalar L N)
  let holderMask ← $ᵗ BLSScalar
  let tape ← $ᵗ PSDate.Privacy.Board p.date
  pure ⟨⟨r₁,r₂,shift,mask,holderMask⟩,rho,tape⟩

def keep (w : Credential L) (t : Coins L N) (rho : Fin N → BLSScalar) : Bool :=
  let v := walletPoints p.bases p.layout w t rho
  decide (v.blinded ≠ 0 ∧ ∀ j, v.commitments j ≠ 0)

variable (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Credential L) (r : Draw p)

def opening : BLSScalar × BLSScalar := (selected p w.value,r.rho p.date.position)

def prepared : Front L N D :=
  front p n hash (walletPoints p.bases p.layout w r.t r.rho) (w.value ∘ p.layout.rev)

local notation "F" => prepared p n hash w r

def queries : Fin 3 → Address L N D :=
  ![.holder F (r.t.holderMask • p.bases.holderBase),
    .validity F (representation (F).statement r.t.mask),
    .date (dateKey p.date p.bases.pg (F).dateView cyclic (opening p w r) r.tape)]

def answer (a b c : FieldWord) : Packet L N D :=
  ⟨(F).points,(F).disclosed,
    honestHolder (w.holder + r.t.shift) r.t.holderMask (scalarAnswer a),
    honestProof (secrets w r.t r.rho) r.t.mask (scalarAnswer b),
    produce p.date p.bases.pg (F).dateView cyclic (opening p w r) r.tape c⟩

def readQueries (o : Packet L N D) : Fin 3 → Address L N D :=
  let f := front p n hash o.points o.disclosed
  ![.holder f (holderFirst f.statement o.holder),
    .validity f (firstMessage f.statement o.validity),
    .date (readKey p.date p.bases.pg f.dateView o.date)]

local notation "Q" => queries p n hash cyclic w r
local notation "A" => answer p n hash cyclic w r

def wallet (H : Address L N D → FieldWord) : Packet L N D :=
  A (H (Q 0)) (H (Q 1)) (H (Q 2))

theorem distinct_queries : Q 1 ≠ Q 0 ∧ Q 2 ≠ Q 0 ∧ Q 2 ≠ Q 1 := by
  refine ⟨?_,?_,?_⟩ <;> intro h <;> cases h

variable [DecidableEq (Address L N D)]

def readPacket (start : Table L N D) (r : Draw p) : ProbComp (Result L N D) :=
  if keep p w r.t r.rho then do
    let addr := queries p n hash cyclic w r
    let (a,t₁) ← (roStep (addr 0)).run start
    let (b,t₂) ← (roStep (addr 1)).run t₁
    let (c,t₃) ← (roStep (addr 2)).run t₂
    pure (some (answer p n hash cyclic w r a b c),t₃)
  else pure (none,start)

noncomputable def threeRead (start : Table L N D) : ProbComp (Result L N D) :=
  draws p >>= readPacket p n hash cyclic w start

end DeviceBinding.SharpVec.Honest
