-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Holders.Exercise

/-! Running the compiled action. The service has no observer callback
between releases. Rejected and cached batches leave the journal exactly as is. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {L N D k n h : ℕ} {Raw S : Type} (p : Config L N D)
    (pm : PolynomialPseudonymPortConfig N k) (pol : Policy L Raw)
    [DecidableEq (Address L N D)]
local notation "Ch" => channel p pm pol

variable {B : Type} (hear : S → Reply L N D k n → S)
    (signer : Item L Raw → ProbComp (Option Signature))
    (present : (channel p pm pol).Message → Option (channel p pm pol).Signature → ((channel p pm pol).Nonce × (channel p pm pol).Table) →
      ProbComp ((channel p pm pol).Delivery × (channel p pm pol).Table))
    (finish : (channel p pm pol).End (Memory n h S) → Diary n L Raw → ProbComp B)
local notation "play" => Tree.play signer present finish
local notation "St" => Port.State Ch n (Memory n h S)
local notation "readOne" => takeStep (n:=n) (h:=h) (S:=S) p pm pol
local notation "ack" => endStep (h:=h) p pm pol hear

def askOpen (u : Fin h) : Action L N D k n h Raw S where
  choose s := pure (.corrupt u,s)
  hear := hear

variable (owner : Fin n → Fin h) (z : Port.State (channel p pm pol) n (Memory n h S)) (u : Fin h) (x : BLSScalarˣ)
    (v : Fin n → Option Signature) (j : Diary n L Raw)
local notation "request" => packet p pm pol owner (askOpen hear u)
local notation "xs" => roster owner z.mem.accounts u

theorem atomic (o : Fin n → Item L Raw) (r : Fin n → Signature)
    (key : z.mem.accounts.keys u = some x) (fresh : z.mem.accounts.released u = none)
    (cap : z.mem.accounts.credit = z.cap.corruptions)
    (room : (xs).length ≤ z.cap.corruptions)
    (live : ∀ i ∈ xs, z.openSlots i = some (o i) ∧ allowed p pm pol (o i) ∧ v i = some (r i)) :
    let rs := filled r xs
    play (Port.compile request z) v j =
      finish (⟨hear z.mem.publicState (.opened x.val rs),settle z.mem.accounts u rs,.idle⟩,
        z.table,z.trail) (drain o r xs j) := by
  have E : startBatch owner z.mem.accounts u = .batch u x xs [] := by
    simp [startBatch,key,fresh,cap,room]
  let w := { z with mem := { z.mem with job := .batch u x xs [] } }
  have H := sweep p pm pol hear signer present finish u x o r n w v j xs [] rfl
    (once owner z.mem.accounts u).1 (once owner z.mem.accounts u).2 room live
  simpa only [packet,askOpen,beginStep,prepare,pure_bind,List.cons_append,
    Port.compile,Tree.play,Port.act,receive,E,w,List.reverse_nil,List.nil_append] using H

theorem cached_play (rs : Bundle n) (key : z.mem.accounts.keys u = some x)
    (used : z.mem.accounts.released u = some rs) :
    play (Port.compile request z) v j =
      finish (⟨hear z.mem.publicState (.opened x.val rs),z.mem.accounts,.idle⟩,
        z.table,z.trail) j := by
  have E : startBatch owner z.mem.accounts u = .cached x rs := by simp [startBatch,key,used]
  let w := { z with mem := (⟨hear z.mem.publicState (.opened x.val rs),z.mem.accounts,.idle⟩ : Memory n h S) }
  have H := emptySweep p pm pol hear signer present finish w n v j rfl
  simpa only [packet,askOpen,beginStep,prepare,pure_bind,List.cons_append,
    Port.compile,Tree.play,Port.act,receive,E,w,commit,respond] using H

theorem denied_play (deny : startBatch owner z.mem.accounts u = .deny) :
    play (Port.compile request z) v j =
      finish (⟨hear z.mem.publicState .unavailable,z.mem.accounts,.idle⟩,z.table,z.trail) j := by
  let w := { z with mem := (⟨hear z.mem.publicState .unavailable,z.mem.accounts,.idle⟩ : Memory n h S) }
  have H := emptySweep p pm pol hear signer present finish w n v j rfl
  simpa only [packet,askOpen,beginStep,prepare,pure_bind,List.cons_append,
    Port.compile,Tree.play,Port.act,receive,deny,w,commit,respond] using H

end DeviceBinding.SharpVec.WithPm.Mixed.Group
