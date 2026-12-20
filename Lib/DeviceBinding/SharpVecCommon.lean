-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecClient

/-! Two genuine signing requests to the vector issuer. Returned rows
carry the whole signed input and reconstruct ready wallet credentials. -/

namespace DeviceBinding.SharpVec.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

variable {L N D : ℕ} {Raw : Type} (p : Config L N D)
    (x : BLSScalar) (policy : Policy L Raw)

structure Holder (L : ℕ) (Raw : Type) where
  raw : Fin L → Raw
  point : BlsG1
  scalar : BLSScalar

def Holder.ask (i : Holder L Raw) : Ask L Raw := (i.point,i.raw)

def Cleared (i : Holder L Raw) : Prop :=
  Admissible p policy i.raw i.point i.scalar

def signedRow (i : Holder L Raw) (a : Entry L Raw) : Credential L :=
  credential i.scalar a.input a.reply

theorem row_ready (setup : Setup p x) (i : Holder L Raw)
    (ok : Cleared p policy i) (e : BLSScalar) {a : Entry L Raw}
    (hi : issue p x policy i.raw i.point e = some a) :
    Logged p x policy i.raw i.point a ∧
    request policy i.raw i.point = some a.input ∧
    Ready p (signedRow i a) x := by
  have log := (exact_entry p x policy i.raw i.point e hi).2
  have req := (request_iff policy i.raw i.point a.input).mpr
    ⟨log.2.2.2.1,log.2.2.2.2.1,log.2.2.2.2.2.1,log.2.2.2.2.2.2.1⟩
  exact ⟨log,req,(ready_of_issue p x policy i.raw i.point i.scalar setup ok e hi).2⟩

def choose (a b : Credential L) (side : Bool) : Credential L := if side then b else a



abbrev Replies := Option Signature × Option Signature

structure Evidence (L N D : ℕ) (Raw : Type) where
  params : Config L N D
  issuer : BLSScalar
  calls : Ledger L Raw
  replies : Replies
  log : Log L Raw
  initial : Table L N D

variable (i j : Holder L Raw)

def requests : OracleComp (SignerSpec L Raw) Replies := do
  let a ← liftM ((SignerSpec L Raw).query (.inr i.ask))
  let b ← liftM ((SignerSpec L Raw).query (.inr j.ask))
  pure (a,b)

theorem request_calls :
    IsQueryBoundP (requests i j) (fun t => t.isRight = true) 2 := by
  simp [requests,isQueryBoundP_query_bind_iff]

def ledger (e f : BLSScalar) : Ledger L Raw := [(i.ask,e),(j.ask,f)]

def receipts (e f : BLSScalar) : Replies :=
  (reply p x policy (i.ask,e),reply p x policy (j.ask,f))

theorem requests_law :
    (simulateQ (signer p x policy) (requests i j)).run [] = (do
      let e ← $ᵗ BLSScalar
      let f ← $ᵗ BLSScalar
      pure (receipts p x policy i j e f,ledger i j e f)) := by
  simp only [requests,simulateQ_bind,simulateQ_spec_query,signer,StateT.run,
    simulateQ_pure]
  rfl

theorem ledger_log (e f : BLSScalar) :
    successful p x policy (ledger i j e f) =
      (issue p x policy i.raw i.point e).toList ++
      (issue p x policy j.raw j.point f).toList := by
  rw [ledger,show [(i.ask,e),(j.ask,f)] = [(i.ask,e)] ++ [(j.ask,f)] by rfl,appended,
    show [(i.ask,e)] = [] ++ [(i.ask,e)] by rfl,appended]
  rfl

end DeviceBinding.SharpVec.Honest.Online.Common
