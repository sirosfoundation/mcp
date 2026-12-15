-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePair
import DeviceBinding.DateRangePort
import DeviceBinding.G9BbsPort

/-! # The real BBS and DATE scalar verifiers on one typed presentation

A configuration has neither a device nor a pseudonym slot. Each output
carries one nonce shared by both statements. The range commitment is read
directly from the corresponding signed coordinate. Context and parameter
registration, the envelope digest and raw decoding remain external.
-/

namespace DeviceBinding.BbsDate
open Star Socket AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

structure Config (L N : ℕ) (Msg : Type) where
  setup : BbsIssuerSetup L
  issuer : ConfiguredBbsPublicKey setup
  width : L ≤ 128
  pg : PedGens BlsG1
  context : Octets
  indexes : Fin N → Fin L
  unique : (List.ofFn indexes).Nodup
  date : DateRangePortConfig N
  encode : Msg → BLSScalar
  admits : (Fin L → Msg) → Prop

structure Packet (L N : ℕ) (Msg : Type) where
  statement : G9.RuntimeBbsStatement L N
  bbs : Agm.Bbs.Proof BLSScalar
  dateProof : Agm.Range.Proof BLSScalar BlsG1
  digest : BindingDigest
  disclosed : List (Fin L × Msg)

namespace Config
variable {L N : ℕ} {Msg : Type} (C : Config L N Msg)

local notation "Output" => Packet L N Msg

private theorem octets_length (word : ByteArray) : (octets word).length = word.size := by
  cases word
  simp [octets, ByteArray.size]

def request (n : ByteArray) : BbsPortRequest L N :=
  ⟨C.setup.generators,C.pg,C.indexes,framePresentationHeader (octets n) C.context⟩

def dateView (o : Output) : DateRangePortStatement :=
  ⟨o.statement.fields.commitments C.date.position,o.digest,
    ⟨octets o.statement.nonce.val,by rw [octets_length]; exact o.statement.nonce.property⟩⟩

def Checks (o : Output) : Prop :=
  o.statement.fields.domain = C.issuer.domain ∧
  bbsSocketDisclosures L (o.statement.fields.native (C.request o.statement.nonce.val)) =
    o.disclosed.map (fun x => (x.1,C.encode x.2)) ∧
  (o.disclosed.map Prod.fst).Nodup ∧ (o.disclosed.map Prod.fst).Disjoint (List.ofFn C.indexes)

open Classical in
noncomputable def check (o : Output) : Bool := decide (C.Checks o)

theorem check_iff (o : Output) : C.check o = true ↔ C.Checks o := by
  simp [check]

theorem payload_inj {s t : G9.RuntimeBbsStatement L N} {a b : BbsPortFirst N}
    (h : bbsPortPayload (C.request s.nonce.val) s.fields a =
      bbsPortPayload (C.request t.nonce.val) t.fields b) : s = t ∧ a = b := by
  obtain ⟨fieldsEqual, firstEqual, headersEqual⟩ :=
    bbsPortPayload_inj_headers _ _ C.width h
  have fit (u : G9.RuntimeBbsStatement L N) : (octets u.nonce.val).length < 256 ^ 4 :=
    (octets_length _).trans_lt (u.nonce.property.trans_lt (by decide))
  have same := (framePresentationHeader_inj (fit s) (fit t) headersEqual).1
  have nonceEqual := Subtype.ext (by simpa only [bytes_octets] using congrArg bytes same)
  exact ⟨by cases s; cases t; cases fieldsEqual; cases nonceEqual; rfl,firstEqual⟩

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def pairing : Agm.Bbs.PairingData BLSScalar BlsG1 BlsG2 GT :=
  ⟨pair,C.setup.bp2,C.issuer.point⟩

def corePort : ScalarVerifierPort Output where
  Stmt := G9.RuntimeBbsStatement L N
  Proof := Agm.Bbs.Proof BLSScalar
  Commit := BbsPortFirst N
  fs := {
    checks s := (bbsPortFs (C.request s.nonce.val) (C.pairing pair)).checks s.fields
    firstMsg s := (bbsPortFs (C.request s.nonce.val) (C.pairing pair)).firstMsg s.fields
    chal _ a := a.c.val }
  statement := Packet.statement
  proof := Packet.bbs
  payload s := bbsPortPayload (C.request s.nonce.val) s.fields
  payload_inj _ _ _ _ := C.payload_inj

def ports : Fin 2 → ScalarVerifierPort Output :=
  Fin.cases (C.corePort pair) (fun _ => C.date.verifierPort C.pg C.dateView Packet.dateProof)

def plugin : ScalarPluginPort (C.ports pair 1) C.pg :=
  C.date.pluginPort C.pg C.dateView Packet.dateProof

end Config
end DeviceBinding.BbsDate
