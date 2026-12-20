-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayNative
import DeviceBinding.BbsDatePair

/-! A public three-slot setting, ordered holder, validity, DATE. Each
challenge is one raw word of the tagged logical oracle. The issuer
exponent never occurs in the setting. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

abbrev Statements : Fin 3 → Type :=
  Fin.cases Front (Fin.cases Front (fun _ => DateRangePortStatement))

abbrev Proofs : Fin 3 → Type :=
  Fin.cases (HolderProof BLSScalar × FieldWord)
    (Fin.cases (Proof BLSScalar × FieldWord) (fun _ => DateProof × FieldWord))

abbrev Firsts (d : Request) : Fin 3 → Type :=
  Fin.cases BlsG1 (Fin.cases (BlsG1 × BlsG1 × BlsG1)
    (fun _ => DateRangePortFirst d.digitCount))

def holderFS : CompactFS Front (HolderProof BLSScalar) BlsG1 Nat where
  checks f := (holderCompact f.statement).checks f.statement
  firstMsg f := holderFirst f.statement
  chal _ t := t.challenge.val

def validityFS : CompactFS Front (Proof BLSScalar) (BlsG1 × BlsG1 × BlsG1) Nat where
  checks f := (compact f.statement).checks f.statement
  firstMsg f := firstMessage f.statement
  chal _ t := t.challenge.val

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)

def address : (i : Fin 3) → Statements i → Firsts d i → Address :=
  Fin.cases Address.holder (Fin.cases Address.validity
    (fun _ s a => Address.date (d.payload s a)))

theorem address_inj (i : Fin 3) (s t : Statements i) (a b : Firsts d i)
    (h : address d i s a = address d i t b) : s = t ∧ a = b := by
  fin_cases i
  · exact Address.holder.inj h
  · exact Address.validity.inj h
  · exact d.payload_inj (Address.date.inj h)

noncomputable def setting :
    StarSetting 3 Statements Proofs (Firsts d) Address FieldWord Decor where
  fs := Fin.cases (compactScalarWordFS holderFS)
    (Fin.cases (compactScalarWordFS validityFS) (fun _ => compactScalarWordFS (d.fs p.pg)))
  stmt := Fin.cases (fun z => front p d n hash z.1.points)
    (Fin.cases (fun z => front p d n hash z.1.points)
      (fun _ z => (front p d n hash z.1.points).dateView))
  proof := Fin.cases (fun z => (z.1.holder,z.2 0))
    (Fin.cases (fun z => (z.1.validity,z.2 1))
      (fun _ z => (z.1.date,z.2 2)))
  hashIn := address d
  hashIn_inj i s a t b h := address_inj d i s t a b h
  ok z := decide (z.1.points.blinded ≠ 0 ∧ z.1.points.commitment ≠ 0)

local notation "V" => setting p d n hash

theorem hash_key (o : Packet) (a : Words) (i : Fin 3) :
    (V).hashOf i (o,a) = key p d n hash o i := by
  fin_cases i <;> rfl

theorem mult : HashMult (V) 1 := by
  intro addr
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o,hi⟩ j ⟨u,hj⟩
  have E := hi.trans hj.symm
  fin_cases i <;> fin_cases j <;> first | rfl | cases E

def slots (_ : Fin 3) := slot1 bbsScalarView BbsDate.ell

theorem slot_bound (i : Fin 3) :
    (slots i).Bound ∧ (slots i).ell ≤ BbsDate.ell :=
  ⟨BbsDate.slot_bound,le_rfl⟩

def siblings (b : ∀ i, Proofs i) : Siblings :=
  ⟨(b 0).1,(b 1).1,(b 2).1⟩

/-- All three siblings belong to the same original, with the original
scalar statements, checks, first messages and distinct scalar challenges. -/
theorem native (z : Decor) (b : ∀ i, Proofs i) (ok : CompatPairs (V) slots z b) :
    Native p d n hash z.1 (siblings b) := by
  let f := front p d n hash z.1.points
  have h := compactScalarWordFS_transcriptPair holderFS f (z.1.holder,z.2 0) (b 0) (ok 0)
  have v := compactScalarWordFS_transcriptPair validityFS f (z.1.validity,z.2 1) (b 1) (ok 1)
  have t := compactScalarWordFS_transcriptPair (d.fs p.pg) f.dateView
    (z.1.date,z.2 2) (b 2) (ok 2)
  exact ⟨⟨v.1,v.2.1,v.2.2.1,fun e => v.2.2.2 (congrArg ZMod.val e)⟩,
    ⟨h.1,h.2.1,h.2.2.1,fun e => h.2.2.2 (congrArg ZMod.val e)⟩, t⟩

end DeviceBinding.SharpDate.Replay
