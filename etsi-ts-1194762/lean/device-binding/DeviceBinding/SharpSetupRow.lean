-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpSetupRecovery
import DeviceBinding.SharpHonestRawAt

/-! Interpretation of the scanned row. A successful response need not
be unique. With admitted encoding injective at the recovered holder,
the raw message is uniquely determined despite duplicate signings.
The holder scalar, value and blinding are from the actual report. -/

namespace DeviceBinding.SharpDate.Keyed
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

open Honest

variable {Raw : Type} (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (x : BLSScalar) (policy : Policy Raw) (log : Online.Log Raw)

/-- Every candidate raw message mapping to this admitted signing input
equals the one selected by this scan. Every duplicate signature is
accounted for at its own signing exponent. -/
def Identified (w : Credential) (a : Entry Raw) : Prop :=
  (∀ m, request policy m (subject p w).1 = some (subject p w) ↔ m = a.raw) ∧
  ∀ b ∈ log, b.input = subject p w → b.raw = a.raw ∧
    (b.reply = (w.tag,w.exponent) ↔ b.reply.2 = w.exponent)

def UniqueRaw (r : Replay.Saved) : Prop :=
  Framed p d n hash x policy log r ∧
  ∃ w rho a, submit p d n hash r = some (.credential w rho) ∧
    Record p x policy log w a ∧ Identified p policy log w a

def HolderEncoding : Prop :=
  ∀ a ∈ log, Online.RawAt.InjectiveAt policy a.input.1

theorem raw_iff (r : Replay.Saved)
    (rows : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (inj : HolderEncoding policy log) :
    UniqueRaw p d n hash x policy log r ↔ Framed p d n hash x policy log r := by
  refine ⟨And.left,fun h => ⟨h,?_⟩⟩
  obtain ⟨_,w,rho,a,_,_,_,out,valid,row,_⟩ := h
  have atPoint := inj a row.member
  rw [row.key] at atPoint
  exact ⟨w,rho,a,out,row,Online.RawAt.matching_rows p x policy w log valid.signed
    atPoint rows row.member row.key⟩

end DeviceBinding.SharpDate.Keyed
