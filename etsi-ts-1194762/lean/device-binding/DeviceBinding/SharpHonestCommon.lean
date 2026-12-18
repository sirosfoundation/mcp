-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyObservation
import DeviceBinding.SharpHonestClient

/-! Two previously enrolled holders, one challenge presentation.
The issuer can see the same two ordered records in both experiments,
including the exact signing replies. Only the choice of presenter is
private. The actual online generation of both rows follows separately. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 450000
set_option maxRecDepth 8192

open OracleComp OracleSpec

variable {Raw : Type} (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw)

structure Holder (Raw : Type) where
  raw : Raw
  point : BlsG1
  scalar : BLSScalar

def Holder.ask (i : Holder Raw) : Ask Raw := (i.point,i.raw)

def Cleared (i : Holder Raw) : Prop :=
  ∃ v, Admissible p d policy i.raw i.point i.scalar v

def signedRow (i : Holder Raw) (a : Entry Raw) : Credential :=
  credential i.scalar a.input a.reply

theorem row_ready (setup : Setup p x) (i : Holder Raw)
    (ok : Cleared p d policy i) (e : BLSScalar) {a : Entry Raw}
    (hi : issue p x policy i.raw i.point e = some a) :
    Logged p x policy i.raw i.point a ∧
    request policy i.raw i.point = some a.input ∧
    Ready p d (signedRow i a) x := by
  obtain ⟨v,hv⟩ := ok
  have log := (exact_entry p x policy i.raw i.point e hi).2
  have req := (request_iff policy i.raw i.point a.input).mpr
    ⟨log.2.2.2.1,log.2.2.2.2.1,log.2.2.2.2.2.1,log.2.2.2.2.2.2.1⟩
  exact ⟨log,req,(ready_of_issue p d x policy i.raw i.point i.scalar v setup hv e hi).2⟩

abbrev FixedView (Raw : Type) :=
  Parameters × Request × BLSScalar × Log Raw × PluginNonce × Privacy.Full

variable [DecidableEq Address] (initial : Table)

/-- Per-nonce one-presentation law, used only for the two ready rows
after both signing requests have succeeded. -/
def EqualAt (n : PluginNonce) (a b : Credential) : Prop :=
  Privacy.observed p d n hash cyclic a x initial =ᵈ
    Privacy.observed p d n hash cyclic b x initial

theorem empty_equal (n : PluginNonce) (a b : Credential)
    (ha : Ready p d a x) (hb : Ready p d b x) :
    EqualAt p d hash cyclic x (fun _ => none) n a b :=
  Privacy.full_two p d n hash cyclic a x b ha hb

def choose (a b : Credential) (side : Bool) : Credential := if side then b else a

variable (i j : Holder Raw) (a b : Entry Raw) (n : PluginNonce)

noncomputable def fixed (side : Bool) : ProbComp (FixedView Raw) :=
  (fun t => (p,d,x,[a,b],n,t)) <$> Privacy.observed p d n hash cyclic
    (choose (signedRow i a) (signedRow j b) side) x initial

theorem fixed_equal
    (law : EqualAt p d hash cyclic x initial n (signedRow i a) (signedRow j b)) :
    fixed p d hash cyclic x initial i j a b n false =ᵈ
      fixed p d hash cyclic x initial i j a b n true :=
  EvalDistEq.map law (fun t => (p,d,x,[a,b],n,t))

theorem fixed_empty (ha : Ready p d (signedRow i a) x) (hb : Ready p d (signedRow j b) x) :
    fixed p d hash cyclic x (fun _ => none) i j a b n false =ᵈ
      fixed p d hash cyclic x (fun _ => none) i j a b n true :=
  fixed_equal p d hash cyclic x _ i j a b n (empty_equal p d hash cyclic x n _ _ ha hb)

/-- Exact issuance witnesses supply all premises of the one-wallet
comparison. No equality of holder points, signing keys of holders,
raw inputs, encoded values or replies is used. -/
theorem fixed_issued (setup : Setup p x)
    (left : Cleared p d policy i) (right : Cleared p d policy j)
    (e f : BLSScalar)
    (hi : issue p x policy i.raw i.point e = some a)
    (hj : issue p x policy j.raw j.point f = some b) :
    Logged p x policy i.raw i.point a ∧ Logged p x policy j.raw j.point b ∧
    fixed p d hash cyclic x (fun _ => none) i j a b n false =ᵈ
      fixed p d hash cyclic x (fun _ => none) i j a b n true := by
  obtain ⟨la,_,ha⟩ := row_ready p d x policy setup i left e hi
  obtain ⟨lb,_,hb⟩ := row_ready p d x policy setup j right f hj
  exact ⟨la,lb,fixed_empty p d hash cyclic x i j a b n ha hb⟩


end DeviceBinding.SharpDate.Honest.Online.Common
