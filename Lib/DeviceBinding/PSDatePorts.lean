-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePublic
import Socket.Credential.PSHonest

/-! # The existing DATE verifier with a Pointcheval–Sanders core

One registered layout, one signing domain per issuer key. The PS hash
address is a typed statement and recomputed first message. The DATE
address uses the original DATE payload. Distinct tags separate them.
A common public nonce and digest and one list of commitments feed both.
No claim of a wire format, external digest derivation or an Annex PS
profile. The two logical oracle answers have the same type as in the
BBS and DATE example. -/

namespace DeviceBinding.PSDate

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

structure Config (L N D : ℕ) (Msg : Type) where
  pg : PedGens BlsG1
  base : BlsG2
  context : Octets
  pos : Fin N → Fin L
  unique : (List.ofFn pos).Nodup
  rev : Fin D → Fin L
  distinct : (List.ofFn rev).Nodup
  disjoint : (List.ofFn rev).Disjoint (List.ofFn pos)
  date : DateRangePortConfig N
  encode : Msg → BLSScalar
  admits : (Fin L → Msg) → Prop

structure Packet (L N D : ℕ) (Msg : Type) where
  issuer : PS.Public BlsG2 L
  commitments : Fin N → BlsG1
  disclosed : Fin D → Msg
  digest : BindingDigest
  nonce : PluginNonce
  auth : PS.Proof BLSScalar BlsG1 L N
  dateProof : Agm.Range.Proof BLSScalar BlsG1

abbrev Core (L N D : ℕ) :=
  PS.Statement BLSScalar BlsG1 BlsG2 (Octets × BindingDigest × PluginNonce) L N D

abbrev First (GT : Type) (N D : ℕ) := PS.First BLSScalar BlsG1 GT N D

abbrev Address (GT : Type) (L N D : ℕ) := (Core L N D × First GT N D) ⊕ ByteArray

abbrev Statements (L N D : ℕ) : Fin 2 → Type :=
  Fin.cases (Core L N D) (fun _ => DateRangePortStatement)

abbrev Proofs (L N : ℕ) : Fin 2 → Type :=
  Fin.cases (PS.Proof BLSScalar BlsG1 L N × FieldWord)
    (fun _ => Agm.Range.Proof BLSScalar BlsG1 × FieldWord)

namespace Config

variable {L N D : ℕ} {Msg : Type} (C : Config L N D Msg)

local notation "Output" => Packet L N D Msg

def coreView (o : Output) : Core L N D :=
  ⟨o.issuer,(C.context,o.digest,o.nonce),C.pos,o.commitments,C.rev,C.encode ∘ o.disclosed⟩

def dateView (o : Output) : DateRangePortStatement :=
  ⟨o.commitments C.date.position,o.digest,o.nonce⟩

def datePort :=
  C.date.verifierPort C.pg C.dateView Packet.dateProof

def plugin : ScalarPluginPort C.datePort C.pg :=
  C.date.pluginPort C.pg C.dateView Packet.dateProof

abbrev Firsts (GT : Type) : Fin 2 → Type :=
  Fin.cases (First GT N D) (fun _ => DateRangePortFirst C.date.digitCount)

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def coreFs : CompactFS (Core L N D) (PS.Proof BLSScalar BlsG1 L N) (First GT N D) Nat where
  checks := (PS.fs e C.base C.pg).checks
  firstMsg := (PS.fs e C.base C.pg).firstMsg
  chal _ p := p.challenge.val

def address : (i : Fin 2) → Statements L N D i → C.Firsts GT i → Address GT L N D :=
  Fin.cases (fun x a => .inl (x,a)) (fun _ x a => .inr (C.date.payload x a))

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem address_inj (i : Fin 2) (s t : Statements L N D i) (a b : C.Firsts GT i)
    (h : C.address i s a = C.address i t b) : s = t ∧ a = b := by
  fin_cases i
  · exact Prod.mk.inj (Sum.inl.inj h)
  · exact C.date.payload_inj (Sum.inr.inj h)

noncomputable def setting : StarSetting 2 (Statements L N D) (Proofs L N) (C.Firsts GT)
    (Address GT L N D) FieldWord (BbsDate.Decorated Output) where
  fs := Fin.cases (compactScalarWordFS (C.coreFs e))
    (fun _ => compactScalarWordFS C.datePort.fs)
  stmt := Fin.cases (fun o => C.coreView o.1) (fun _ o => C.dateView o.1)
  proof := Fin.cases (fun o => (o.1.auth,o.2 0)) (fun i o => (o.1.dateProof,o.2 i.succ))
  hashIn := C.address
  hashIn_inj i s a t b h := C.address_inj i s t a b h
  ok _ := true

theorem mult : HashMult (C.setting e) 1 := by
  intro addr
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o,hi⟩ j ⟨u,hj⟩
  have E := hi.trans hj.symm
  fin_cases i <;> fin_cases j <;> first | rfl | cases E

end Config

end DeviceBinding.PSDate
