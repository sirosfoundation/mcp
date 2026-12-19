-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpBlockCore
import DeviceBinding.DatePmProjection

/-! A fourth challenge on the same logical table. The PM slot is
prepended so the installed three-slot setting is exactly the tail.
Slot numbering does not prescribe the wallet's query order. -/

namespace DeviceBinding.SharpVec.WithPm
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

structure Submission (L N D k : ℕ) where
  packet : Packet L N D
  nym : BlsG1
  proof : Pseudonym.Proof BLSScalar k

abbrev Hash (L N D : ℕ) := ByteArray ⊕ Address L N D
abbrev Words := Fin 4 → FieldWord
abbrev Out (L N D k : ℕ) := Submission L N D k × Words
abbrev Stmts (L N D k : ℕ) : Fin 4 → Type :=
  Fin.cases (PolynomialPseudonymPortStatement k) (Replay.Statements L N D)
abbrev Proofs (L N k : ℕ) : Fin 4 → Type :=
  Fin.cases (Pseudonym.Proof BLSScalar k × FieldWord) (Replay.Proofs L N)
abbrev First (k : ℕ) : Fin 4 → Type :=
  Fin.cases (Pseudonym.First BlsG1 k) (Replay.Firsts p)

def tail (o : Out L N D k) : Replay.Decor L N D := (o.1.packet,fun i => o.2 i.succ)
def input (o : Submission L N D k) : DatePm.Input N :=
  let f := front p n hash o.packet.points o.packet.disclosed
  ⟨o.packet.points.commitments,f.digest,n,o.nym⟩

local notation "S" => (Replay.setting p n hash)

noncomputable def address : (i : Fin 4) → Stmts L N D k i → First p k i → Hash L N D :=
  Fin.cases (fun s t => .inl (pm.payload s t)) (fun i s t => .inr ((S).hashIn i s t))

theorem inj (i : Fin 4) (s : Stmts L N D k i) (a : First p k i)
    (t : Stmts L N D k i) (b : First p k i)
    (h : address p n hash pm i s a = address p n hash pm i t b) : s = t ∧ a = b := by
  cases i using Fin.cases with
  | zero => exact pm.payload_inj (Sum.inl.inj h)
  | succ j => exact (S).hashIn_inj j s a t b (Sum.inr.inj h)

noncomputable def setting :
    StarSetting 4 (Stmts L N D k) (Proofs L N k) (First p k)
      (Hash L N D) FieldWord (Out L N D k) where
  fs := Fin.cases (compactScalarWordFS (pm.fs p.bases.pg)) (S).fs
  stmt := Fin.cases (fun z => (input p n hash z.1).pm pm) (fun i z => (S).stmt i (tail z))
  proof := Fin.cases (fun z => (z.1.proof,z.2 0)) (fun i z => (S).proof i (tail z))
  hashIn := address p n hash pm
  hashIn_inj := inj p n hash pm
  ok z := (S).ok (tail z)

local notation "V" => (setting p n hash pm)
theorem old_keys (o : Out L N D k) (i : Fin 3) :
    (V).hashOf i.succ o = Sum.inr (Replay.key p n hash o.1.packet i) :=
  congrArg Sum.inr (Replay.hash_key p n hash o.1.packet (tail o).2 i)

theorem mult : HashMult (V) 1 := by
  intro a
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o,hi⟩ j ⟨z,hj⟩
  have E := hi.trans hj.symm
  fin_cases i <;> fin_cases j <;> first | rfl | cases E

def slots (_ : Fin 4) := slot1 bbsScalarView BbsDate.ell
theorem charges (i : Fin 4) : (slots i).Bound ∧ (slots i).ell ≤ BbsDate.ell :=
  ⟨BbsDate.slot_bound,le_rfl⟩

def prev (b : ∀ i, Proofs L N k i) : ∀ i, Replay.Proofs L N i :=
  fun i => b i.succ

theorem project (o : Out L N D k) (b : ∀ i, Proofs L N k i)
    (pairs : CompatPairs (V) slots o b) :
    CompatPairs (S) Replay.slots (tail o) (prev b) ∧
    (pm.fs p.bases.pg).TranscriptPair ((input p n hash o.1).pm pm) o.1.proof (b 0).1 :=
  ⟨fun i => pairs i.succ,
    compactScalarWordFS_transcriptPair (pm.fs p.bases.pg) _ (o.1.proof,o.2 0) (b 0) (pairs 0)⟩

end DeviceBinding.SharpVec.WithPm
