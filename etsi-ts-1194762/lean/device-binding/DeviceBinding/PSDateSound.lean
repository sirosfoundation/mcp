-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePorts
import Socket.Credential.JointPublic

/-! # Soundness adapter for PS and the existing DATE plugin

All messages and the PS credential are extracted by the PS reader.
The date extractor is unchanged. The selected commitment is obtained
by projecting the very same original packet in the registered order.
This is a typed logical-oracle layout. -/

namespace DeviceBinding.PSDate.Config

open Star Socket Socket.Credential AcceptedTranscript

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg : Type} (C : Config L N D Msg)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

local notation "Output" => Packet L N D Msg
local notation "Decor" => BbsDate.Decorated Output

def disclosed (o : Output) := List.ofFn (fun j => (C.rev j,o.disclosed j))

def frame : Frame (PS.scheme e C.base L) BlsG1 Msg Decor 1 where
  pg := C.pg
  enc := C.encode
  admits := C.admits
  pkOf o := o.1.issuer
  context _ := ()
  commitments o := List.ofFn o.1.commitments
  indices _ := List.ofFn C.pos
  disclosed o := C.disclosed o.1
  Statement _ := DateRangePortStatement
  statement _ o := C.dateView o.1
  meaning _ := C.date.meaning C.pg
  wire _ _ := C.date.wire

noncomputable def pair : Pair (PS.scheme e C.base L) BlsG1 Msg (C.setting e) where
  frame := C.frame e
  slots _ := slot1 bbsScalarView BbsDate.ell
  core o b := .inl (PS.extract (C.coreView o.1) o.1.auth b.1)
  plugin _ o b := C.date.extract C.pg (C.dateView o.1) o.1.dateProof b.1

theorem core_sound (k : PS.Secret BLSScalar L) (o : Decor) (b : Proofs L N 0)
    (key : o.1.issuer = PS.publicKey C.base k)
    (h : CompatPair ((C.setting e).fs 0) ((C.pair e).slots 0)
      ((C.setting e).stmt 0 o) ((C.setting e).proof 0 o) b) :
    (C.frame e).CoreHolds k o ((C.pair e).core o b) := by
  have E := compactScalarWordFS_transcriptPair (C.coreFs e) (C.coreView o.1)
    (o.1.auth,o.2 0) b h
  have T : (PS.fs e C.base C.pg).TranscriptPair (C.coreView o.1) o.1.auth b.1 :=
    ⟨E.1,E.2.1,E.2.2.1,fun v => E.2.2.2 (congrArg ZMod.val v)⟩
  obtain ⟨op,first,vis,sig⟩ := PS.extracted e C.base C.pg (C.coreView o.1) o.1.auth b.1 T
  refine ⟨op,first,?_,?_⟩
  · intro j hj
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hj
    exact vis _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  · change PS.verify e C.base o.1.issuer _ _ at sig
    rw [key] at sig
    exact sig

theorem sound : (C.pair e).Sound := by
  constructor
  · exact fun _ _ => rfl
  · exact fun o _ _ => C.date.wired C.pg (C.dateView o.1) o.1.commitments rfl
  · exact fun k o b _ => C.core_sound e k o b
  · intro p o b _ h
    exact C.date.sound C.pg (compactScalarWordFS_transcriptPair (C.date.fs C.pg)
      (C.dateView o.1) (o.1.dateProof,o.2 p.succ) b h)
  · intro M _ o _ p
    change ([C.date.position.val].filterMap fun b =>
      ((List.ofFn C.pos)[b]?).map fun j => C.encode (M j)).length = 1
    simp [List.getElem?_ofFn,C.date.position.isLt]

theorem shape (o : Decor) (_ : (C.setting e).ok o = true) : (C.pair e).frame.SetLayout o := by
  have E : (C.disclosed o.1).map Prod.fst = List.ofFn C.rev := by
    rw [disclosed,List.map_ofFn]
    rfl
  refine ⟨C.unique,E.symm ▸ C.distinct,?_,?_⟩
  · change ((C.disclosed o.1).map Prod.fst).Disjoint (List.ofFn C.pos)
    rw [E]
    exact C.disjoint
  · intro p
    change ([C.date.position.val].filterMap fun b => (List.ofFn C.pos)[b]?).Nodup
    simp [List.getElem?_ofFn,C.date.position.isLt]

noncomputable def relation : (C.pair e).frame.PublicRelation where
  verify pk _ := PS.verify e C.base pk
  predicate _ _ values w := values.map ZMod.val = [w.1] ∧ C.date.lo ≤ w.1 ∧ w.1 ≤ C.date.hi

theorem implements (k : PS.Secret BLSScalar L) :
    (C.pair e).frame.Implements (C.relation e) k := by
  refine ⟨fun _ _ h => h,?_⟩
  intro p stmt ops w _ h
  have range := C.date.packed_relation C.pg stmt ops w h
  change (ops.map Prod.fst).map ZMod.val = [w.1] ∧ C.date.lo ≤ w.1 ∧ w.1 ≤ C.date.hi
  rw [List.map_map]
  exact range


/-- The interval is checked on a coordinate of the authenticated
vector. The position in the commitment block need not be that index. -/
theorem signedDate (o : Decor) (w : (C.pair e).frame.CompositeWitness)
    (h : (C.pair e).frame.PublicHolds (C.relation e) o w) :
    PS.verify e C.base o.1.issuer w.core.values w.core.witness ∧
    C.date.lo ≤ (w.core.values (C.pos C.date.position)).val ∧
    (w.core.values (C.pos C.date.position)).val ≤ C.date.hi := by
  refine ⟨h.2.2.1,?_⟩
  have E := (h.2.2.2.2.2 0).2.2.2
  change ((([C.date.position.val].filterMap fun b =>
    (List.ofFn C.pos)[b]?).map w.core.values).map ZMod.val =
      [(w.aux 0).1]) ∧ C.date.lo ≤ (w.aux 0).1 ∧ (w.aux 0).1 ≤ C.date.hi at E
  have eq : (w.core.values (C.pos C.date.position)).val = (w.aux 0).1 := by
    simpa [List.getElem?_ofFn,C.date.position.isLt] using E.1
  rw [eq]
  exact E.2

variable {Nonce : Type} (encode : Nonce → Octets)

def binds : (i : Fin 2) → Statements L N D i → Nonce → Prop :=
  Fin.cases (fun s n => s.context.2.2.val = encode n)
    (fun _ s n => s.nonce.val = encode n)

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem oneNonce [Fintype Nonce] (inj : Function.Injective encode) :
    NonceBound (binds (L := L) (N := N) (D := D) encode) (fun _ => 1) := by
  classical
  intro i s
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ea := (Finset.mem_filter.mp ha).2
  have eb := (Finset.mem_filter.mp hb).2
  fin_cases i <;> exact inj (Eq.trans (Eq.symm ea) eb)

theorem nonce (o : Decor) (n : Nonce) :
    (∀ i, binds encode i ((C.setting e).stmt i o) n) ↔ o.1.nonce.val = encode n :=
  ⟨fun h => h 0,fun h i => by fin_cases i <;> exact h⟩

end DeviceBinding.PSDate.Config
