-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpProfileAfterContract

/-! A public list of lookups into the one shared cache before the
nonce. A repeated address reads the existing reply. The tape below
is a proof device, with unused coordinates at repeated addresses. -/

namespace DeviceBinding.SharpDate.Profile
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Honest Honest.Online Privacy Privacy.Sampled Keyed Keyed.Live
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


namespace Lookups

variable [DecidableEq Address]

abbrev ListAt := Parameters → List Address

def go : List Address → Table → ProbComp (List FieldWord × Table)
  | [], σ => pure ([],σ)
  | a :: rest, σ => do
    let (w,τ) ← (roStep a).run σ
    let (ws,ρ) ← go rest τ
    pure (w :: ws,ρ)

def read (path : ListAt) (p : Parameters) : ProbComp (List FieldWord × Table) :=
  go (path p) (fun _ => none)

def tape : ℕ → ProbComp (List FieldWord)
  | 0 => pure []
  | n+1 => do
    let w ← $ᵗ FieldWord
    List.cons w <$> tape n

def step (a : Address) (σ : Table) (w : FieldWord) : FieldWord × Table :=
  match σ a with
  | none => (w,Function.update σ a (some w))
  | some v => (v,σ)

def fill : List Address → Table → List FieldWord → List FieldWord × Table
  | [], σ, _ => ([],σ)
  | a :: rest, σ, ws =>
    let (w,τ) := step a σ (ws.headD 0)
    let (vs,ρ) := fill rest τ ws.tail
    (w :: vs,ρ)

def prepare (path : ListAt) (ws : List FieldWord) (p : Parameters) :=
  fill (path p) (fun _ => none) ws

end Lookups

end DeviceBinding.SharpDate.Profile
