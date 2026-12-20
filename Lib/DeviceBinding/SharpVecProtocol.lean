-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpDateCall
import Socket.Credential.SharpVecHolder

namespace DeviceBinding.SharpVec
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-! One typed issuer profile, one layout, one DATE projection. Both
credential challenges use the complete public front. Only DATE uses the
existing native byte payload. The digest interface is public. -/

structure Config (L N D : ℕ) where
  bases : Bases BlsG1 L
  issuer : BlsG1
  layout : Layout L N D
  date : DateRangePortConfig N
  domain : Octets

abbrev Digest (L N D : ℕ) :=
  Config L N D → PluginNonce → (Fin D → BLSScalar) → (Fin N → BlsG1) → BindingDigest

structure Front (L N D : ℕ) where
  params : Config L N D
  nonce : PluginNonce
  digest : BindingDigest
  points : Points BlsG1 N
  disclosed : Fin D → BLSScalar

inductive Address (L N D : ℕ)
  | holder (f : Front L N D) (first : BlsG1)
  | validity (f : Front L N D) (first : Image BLSScalar BlsG1 N D)
  | date (payload : ByteArray)

structure Packet (L N D : ℕ) where
  points : Points BlsG1 N
  disclosed : Fin D → BLSScalar
  holder : Credential.BbsSharp.HolderProof BLSScalar
  validity : Proof BLSScalar L N
  date : SharpDate.DateProof

structure Siblings (L N : ℕ) where
  holder : Credential.BbsSharp.HolderProof BLSScalar
  validity : Proof BLSScalar L N
  date : SharpDate.DateProof

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)

def front (v : Points BlsG1 N) (revealed : Fin D → BLSScalar) : Front L N D :=
  ⟨p,n,hash p n revealed v.commitments,v,revealed⟩

def Front.statement (f : Front L N D) : Statement BLSScalar BlsG1 L N D :=
  ⟨f.params.bases,f.params.issuer,f.params.layout,f.points,f.disclosed⟩

def Front.dateView (f : Front L N D) : DateRangePortStatement :=
  ⟨f.points.commitments f.params.date.position,f.digest,f.nonce⟩

def keyedCheck (x : BLSScalar) (v : Points BlsG1 N) : Bool :=
  decide (p.bases.issuerBase ≠ 0 ∧ p.issuer ≠ 0 ∧ p.issuer = x • p.bases.issuerBase ∧ v.B = x • v.A)

def verify (H : Address L N D → FieldWord) (x : BLSScalar) (o : Packet L N D) : Bool :=
  let f := front p n hash o.points o.disclosed
  let s := f.statement
  keyedCheck p x o.points &&
    decide (s.points.blinded ≠ 0 ∧ ∀ j, s.points.commitments j ≠ 0) &&
    (holderCompact s).accepts s o.holder
      (scalarAnswer (H (.holder f (holderFirst s o.holder)))) &&
    (compact s).accepts s o.validity
      (scalarAnswer (H (.validity f (firstMessage s o.validity)))) &&
    SharpDate.verifyDate p.date p.bases.pg f.dateView (H ∘ Address.date) o.date

variable (o : Packet L N D)
local notation "F" => front p n hash o.points o.disclosed
local notation "S" => Front.statement (front p n hash o.points o.disclosed)

structure Native (b : Siblings L N) : Prop where
  holder : (holderCompact S).TranscriptPair S o.holder b.holder
  validity : (compact S).TranscriptPair S o.validity b.validity
  datePair : (p.date.fs p.bases.pg).TranscriptPair (F).dateView o.date b.date

theorem accepted_key (H : Address L N D → FieldWord) (x : BLSScalar)
    (ok : verify p n hash H x o = true) :
    p.issuer = x • p.bases.issuerBase ∧ o.points.B = x • o.points.A := by
  simp only [verify, keyedCheck, Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ok.1.1.1.1.2.2

end DeviceBinding.SharpVec
