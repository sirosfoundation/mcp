-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecProtocol
import DeviceBinding.BbsDatePair

/-! The holder, validity and DATE checks share one logical oracle.
Only DATE has a byte payload. The two other keys carry the full front. -/

namespace DeviceBinding.SharpVec.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)

abbrev Words := Fin 3 → FieldWord
abbrev Decor (L N D : ℕ) := Packet L N D × Words

def key (o : Packet L N D) : Fin 3 → Address L N D :=
  let f := front p n hash o.points o.disclosed
  Fin.cases (.holder f (holderFirst f.statement o.holder))
    (Fin.cases (.validity f (firstMessage f.statement o.validity))
      (fun _ => .date (SharpDate.readKey p.date p.bases.pg f.dateView o.date)))

theorem key_injective (o : Packet L N D) : Function.Injective (key p n hash o) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | cases h

/-- Only used to evaluate a packet from its recorded replies. -/
def oracle (z : Decor L N D) : Address L N D → FieldWord
  | .holder _ _ => z.2 0
  | .validity _ _ => z.2 1
  | .date _ => z.2 2

theorem oracle_key (z : Decor L N D) (i : Fin 3) :
    oracle z (key p n hash z.1 i) = z.2 i := by
  fin_cases i <;> rfl

def Accepted (x : BLSScalar) (z : Decor L N D) : Prop :=
  verify p n hash (oracle z) x z.1 = true

theorem score (x : BLSScalar) (z : Decor L N D) (H : Address L N D → FieldWord)
    (read : ∀ i, H (key p n hash z.1 i) = z.2 i) :
    Accepted p n hash x z ↔ verify p n hash H x z.1 = true := by
  have a := read 0
  have b := read 1
  have c := read 2
  let f := front p n hash z.1.points z.1.disclosed
  change H (.holder f (holderFirst f.statement z.1.holder)) = z.2 0 at a
  change H (.validity f (firstMessage f.statement z.1.validity)) = z.2 1 at b
  change H (.date (SharpDate.readKey p.date p.bases.pg f.dateView z.1.date)) = z.2 2 at c
  unfold Accepted verify SharpDate.verifyDate
  simp only [Function.comp_apply]
  rw [a,b,c]
  rfl

def Found (z : Decor L N D) (r : Option (Siblings L N)) : Prop :=
  ∃ s, r = some s ∧ Native p n hash z.1 s

abbrev Statements (L N D : ℕ) : Fin 3 → Type :=
  Fin.cases (Front L N D) (Fin.cases (Front L N D) (fun _ => DateRangePortStatement))

abbrev Proofs (L N : ℕ) : Fin 3 → Type :=
  Fin.cases (Credential.BbsSharp.HolderProof BLSScalar × FieldWord)
    (Fin.cases (Proof BLSScalar L N × FieldWord) (fun _ => SharpDate.DateProof × FieldWord))

abbrev Firsts : Fin 3 → Type :=
  Fin.cases BlsG1 (Fin.cases (Image BLSScalar BlsG1 N D)
    (fun _ => DateRangePortFirst p.date.digitCount))

def holderFS : CompactFS (Front L N D) (Credential.BbsSharp.HolderProof BLSScalar) BlsG1 Nat where
  checks f := (holderCompact f.statement).checks f.statement
  firstMsg f := holderFirst f.statement
  chal _ t := t.challenge.val

def validityFS : CompactFS (Front L N D) (Proof BLSScalar L N) (Image BLSScalar BlsG1 N D) Nat where
  checks f := (compact f.statement).checks f.statement
  firstMsg f := firstMessage f.statement
  chal _ t := t.challenge.val

def address : (i : Fin 3) → Statements L N D i → Firsts p i → Address L N D :=
  Fin.cases Address.holder (Fin.cases Address.validity
    (fun _ s a => Address.date (p.date.payload s a)))

theorem address_inj (i : Fin 3) (s t : Statements L N D i) (a b : Firsts p i)
    (h : address p i s a = address p i t b) : s = t ∧ a = b := by
  fin_cases i
  · exact Address.holder.inj h
  · exact Address.validity.inj h
  · exact p.date.payload_inj (Address.date.inj h)

noncomputable def setting :
    StarSetting 3 (Statements L N D) (Proofs L N) (Firsts p)
      (Address L N D) FieldWord (Decor L N D) where
  fs := Fin.cases (compactScalarWordFS holderFS)
    (Fin.cases (compactScalarWordFS validityFS)
      (fun _ => compactScalarWordFS (p.date.fs p.bases.pg)))
  stmt := Fin.cases (fun z => front p n hash z.1.points z.1.disclosed)
    (Fin.cases (fun z => front p n hash z.1.points z.1.disclosed)
      (fun _ z => (front p n hash z.1.points z.1.disclosed).dateView))
  proof := Fin.cases (fun z => (z.1.holder,z.2 0))
    (Fin.cases (fun z => (z.1.validity,z.2 1))
      (fun _ z => (z.1.date,z.2 2)))
  hashIn := address p
  hashIn_inj i s a t b h := address_inj p i s t a b h
  ok z := decide (z.1.points.blinded ≠ 0 ∧ ∀ j, z.1.points.commitments j ≠ 0)

local notation "V" => setting p n hash

theorem hash_key (o : Packet L N D) (a : Words) (i : Fin 3) :
    (V).hashOf i (o,a) = key p n hash o i := by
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

def siblings (b : ∀ i, Proofs L N i) : Siblings L N :=
  ⟨(b 0).1,(b 1).1,(b 2).1⟩

theorem native (z : Decor L N D) (b : ∀ i, Proofs L N i) (ok : CompatPairs (V) slots z b) :
    Native p n hash z.1 (siblings b) := by
  let f := front p n hash z.1.points z.1.disclosed
  have h := compactScalarWordFS_transcriptPair holderFS f (z.1.holder,z.2 0) (b 0) (ok 0)
  have v := compactScalarWordFS_transcriptPair validityFS f (z.1.validity,z.2 1) (b 1) (ok 1)
  have t := compactScalarWordFS_transcriptPair (p.date.fs p.bases.pg) f.dateView
    (z.1.date,z.2 2) (b 2) (ok 2)
  exact ⟨⟨h.1,h.2.1,h.2.2.1,fun e => h.2.2.2 (congrArg ZMod.val e)⟩,
    ⟨v.1,v.2.1,v.2.2.1,fun e => v.2.2.2 (congrArg ZMod.val e)⟩, t⟩

end DeviceBinding.SharpVec.Replay
