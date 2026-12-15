-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDateRecovery

/-! # A typed PS core with any finite collection of scalar proof ports

The core has a structural address. Every plugin uses its own original
payload under its index. The core reader is not specialized to the
DATE predicate or to the pseudonym. The wiring and admission conditions
are separate from all local extraction and verification laws. -/

namespace DeviceBinding.PSDatePm

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192

structure Family (L N D P : ℕ) (Msg Out : Type) where
  pg : PedGens BlsG1
  base : BlsG2
  encode : Msg → BLSScalar
  admits : (Fin L → Msg) → Prop
  ok : Out → Bool
  statement : Out → PSDate.Core L N D
  auth : Out → PS.Proof BLSScalar BlsG1 L N
  visible : Out → Fin D → Msg
  linked : ∀ o, ok o = true → (statement o).values = encode ∘ visible o
  port : Fin P → ScalarVerifierPort Out
  localProof : (i : Fin P) → ScalarPluginPort (port i) pg

namespace Family

variable {L N D P : ℕ} {Msg Out GT : Type} (F : Family L N D P Msg Out)

abbrev Addresses (GT : Type) (L N D P : ℕ) :=
  (PSDate.Core L N D × PSDate.First GT N D) ⊕ (Fin P × ByteArray)

abbrev Decorated (P : ℕ) (Out : Type) := Out × (Fin (P+1) → FieldWord)
abbrev Statements : Fin (P+1) → Type :=
  Fin.cases (PSDate.Core L N D) (fun i => (F.port i).Stmt)
abbrev Proofs : Fin (P+1) → Type :=
  Fin.cases (PS.Proof BLSScalar BlsG1 L N × FieldWord)
    (fun i => (F.port i).Proof × FieldWord)
abbrev Firsts (GT : Type) : Fin (P+1) → Type :=
  Fin.cases (PSDate.First GT N D) (fun i => (F.port i).Commit)

def address : (i : Fin (P+1)) → F.Statements i → F.Firsts GT i → Addresses GT L N D P :=
  Fin.cases (fun s a => .inl (s,a)) (fun i s a => .inr (i,(F.port i).payload s a))

theorem injective (i : Fin (P+1)) (s t : F.Statements i) (a b : F.Firsts GT i)
    (h : F.address i s a = F.address i t b) : s = t ∧ a = b := by
  cases i using Fin.cases with
  | zero => exact Prod.mk.inj (Sum.inl.inj h)
  | succ j => exact (F.port j).payload_inj s a t b (Prod.mk.inj (Sum.inr.inj h)).2

def tag : Addresses GT L N D P → Fin (P+1)
  | .inl _ => 0
  | .inr (p,_) => p.succ

theorem tagged (i : Fin (P+1)) (s : F.Statements i) (a : F.Firsts GT i) :
    tag (F.address i s a) = i := by
  cases i using Fin.cases <;> rfl

variable [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def verifier : CompactFS (PSDate.Core L N D) (PS.Proof BLSScalar BlsG1 L N)
    (PSDate.First GT N D) Nat where
  checks := (PS.fs e F.base F.pg).checks
  firstMsg := (PS.fs e F.base F.pg).firstMsg
  chal _ p := p.challenge.val

noncomputable def setting : StarSetting (P+1) F.Statements F.Proofs (F.Firsts GT)
    (Addresses GT L N D P) FieldWord (Decorated P Out) where
  fs := Fin.cases (compactScalarWordFS (F.verifier e))
    (fun i => compactScalarWordFS (F.port i).fs)
  stmt := Fin.cases (fun o => F.statement o.1) (fun i o => (F.port i).statement o.1)
  proof := Fin.cases (fun o => (F.auth o.1,o.2 0))
    (fun i o => ((F.port i).proof o.1,o.2 i.succ))
  hashIn := F.address
  hashIn_inj i s a t b h := F.injective i s t a b h
  ok o := F.ok o.1

theorem mult : HashMult (F.setting e) 1 := by
  intro x
  apply (Set.ncard_le_one).mpr
  rintro i ⟨o,hi⟩ j ⟨v,hj⟩
  have E := congrArg tag (hi.trans hj.symm)
  exact (F.tagged i _ _).symm.trans (E.trans (F.tagged j _ _))

def disclosed (o : Out) := List.ofFn (fun j => ((F.statement o).revealed j,F.visible o j))

def frame : Frame (PS.scheme e F.base L) BlsG1 Msg (Decorated P Out) P where
  pg := F.pg
  enc := F.encode
  admits := F.admits
  pkOf o := (F.statement o.1).pk
  context _ := ()
  commitments o := List.ofFn (F.statement o.1).commitments
  indices o := List.ofFn (F.statement o.1).pos
  disclosed o := F.disclosed o.1
  Statement i := (F.port i).Stmt
  statement i o := (F.port i).statement o.1
  meaning i := (F.localProof i).meaning
  wire i o := (F.localProof i).wire o.1

noncomputable def pair : Pair (PS.scheme e F.base L) BlsG1 Msg (F.setting e) where
  frame := F.frame e
  slots _ := slot1 bbsScalarView BbsDate.ell
  core o b := .inl (PS.extract (F.statement o.1) (F.auth o.1) b.1)
  plugin i o b :=
    (F.localProof i).extract ((F.port i).statement o.1) ((F.port i).proof o.1) b.1

theorem core_sound (k : PS.Secret BLSScalar L) (o : Decorated P Out) (b : F.Proofs 0)
    (checked : F.ok o.1 = true) (key : (F.statement o.1).pk = PS.publicKey F.base k)
    (h : CompatPair ((F.setting e).fs 0) ((F.pair e).slots 0)
      ((F.setting e).stmt 0 o) ((F.setting e).proof 0 o) b) :
    (F.frame e).CoreHolds k o ((F.pair e).core o b) := by
  have E := compactScalarWordFS_transcriptPair (F.verifier e) (F.statement o.1)
    (F.auth o.1,o.2 0) b h
  have T : (PS.fs e F.base F.pg).TranscriptPair (F.statement o.1) (F.auth o.1) b.1 :=
    ⟨E.1,E.2.1,E.2.2.1,fun v => E.2.2.2 (congrArg ZMod.val v)⟩
  obtain ⟨op,first,vis,sig⟩ := PS.extracted e F.base F.pg (F.statement o.1) (F.auth o.1) b.1 T
  refine ⟨op,first,?_,?_⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact (vis _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).trans (congrFun (F.linked o.1 checked) i)
  · rw [key] at sig
    exact sig

/-- All the local algebra, including every installed extractor, is
discharged. Remaining obligations speak only of the projection of
the original commitments and the raw issuer policy. -/
theorem sound (wires : ∀ o, F.ok o.1 = true → (F.frame e).Wired o)
    (issued : ∀ M, F.admits M → ∀ o, F.ok o.1 = true → (F.frame e).Linked M o) :
    (F.pair e).Sound := by
  refine ⟨fun _ _ => rfl,wires,F.core_sound e,?_,issued⟩
  intro i o b _ h
  exact (F.localProof i).sound _ _ _ (compactScalarWordFS_transcriptPair (F.port i).fs
    ((F.port i).statement o.1) ((F.port i).proof o.1,o.2 i.succ) b h)

end Family

end DeviceBinding.PSDatePm
