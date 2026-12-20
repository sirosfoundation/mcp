-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Attribution

/-! # Adding one plugin to a recovered credential

The enlarged packet projects to the old original. Its core statement,
disclosures, commitment list, signed indices, key and domain are reused.
The new plugin goes at index zero. Old slots keep their relative order.
A change to the original context requires re-establishing the old result
on that projection. This is a deterministic rule on actual returns. -/

namespace Socket.Credential.Frame

variable {F G Msg Out Packet : Type} {L P : ℕ} {I : Scheme F L}

/-- A new plugin can read the entire enlarged packet. Wires index the
existing list of commitments, with no disjointness between plugins. -/
structure Addition (F G Out Packet : Type) where
  original : Packet → Out
  Stmt : Type
  statement : Packet → Stmt
  meaning : Meaning F G Stmt
  wire : Packet → List ℕ

namespace Addition

variable (A : Addition F G Out Packet) (X : Frame I G Msg Out P)

/-- This construction keeps the original admission policy. Any further
issuer restriction needed by the new relation must be checked separately. -/
def extend : Frame I G Msg Packet (P + 1) where
  pg := X.pg
  enc := X.enc
  admits := X.admits
  pkOf := X.pkOf ∘ A.original
  context := X.context ∘ A.original
  commitments := X.commitments ∘ A.original
  indices := X.indices ∘ A.original
  disclosed := X.disclosed ∘ A.original
  Statement := Fin.cases A.Stmt X.Statement
  statement := Fin.cases A.statement (fun p => X.statement p ∘ A.original)
  meaning := Fin.cases A.meaning X.meaning
  wire := Fin.cases A.wire (fun p => X.wire p ∘ A.original)

/-- Only the added slot, over the same projection. -/
def single : Frame I G Msg Packet 1 where
  pg := X.pg
  enc := X.enc
  admits := X.admits
  pkOf := X.pkOf ∘ A.original
  context := X.context ∘ A.original
  commitments := X.commitments ∘ A.original
  indices := X.indices ∘ A.original
  disclosed := X.disclosed ∘ A.original
  Statement _ := A.Stmt
  statement _ := A.statement
  meaning _ := A.meaning
  wire _ := A.wire

def insert (r : X.Results) (s : A.meaning.Result) : (A.extend X).Results :=
  Fin.cases s r

theorem retained (o : Packet) (r : X.Results) (s : A.meaning.Result) (p : Fin P) :
    (A.extend X).indices o = X.indices (A.original o) ∧
    (A.extend X).commitments o = X.commitments (A.original o) ∧
    (A.extend X).wire p.succ o = X.wire p (A.original o) ∧
    (A.extend X).statement p.succ o = X.statement p (A.original o) ∧
    A.insert X r s p.succ = r p ∧ A.insert X r s 0 = s :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The extra guard is imposed on the old scan's particular record. -/
def Guard (o : Packet) (M : Fin L → Msg) : Prop :=
  A.meaning.iss (A.statement o) ((A.wire o).filterMap fun b =>
    ((X.indices (A.original o))[b]?).map fun i => X.enc (M i))

theorem linked (o : Packet) (M : Fin L → Msg) :
    (A.extend X).Linked M o ↔ X.Linked M (A.original o) ∧ A.Guard X o M := by
  constructor
  · intro h
    exact ⟨fun p => h p.succ, h 0⟩
  · rintro ⟨h, g⟩
    exact Fin.cases g h

variable [Field F] [AddCommGroup G] [Module F G]

def Wiring (o : Packet) : Prop :=
  (∀ b ∈ A.wire o, b < (X.commitments (A.original o)).length) ∧
    A.meaning.commits (A.statement o) =
      (A.wire o).map fun b => (X.commitments (A.original o)).getD b 0

omit [Field F] [Module F G] in
theorem wired (o : Packet) :
    (A.extend X).Wired o ↔ X.Wired (A.original o) ∧ A.Wiring X o := by
  constructor
  · intro h
    exact ⟨fun p => h p.succ, h 0⟩
  · rintro ⟨h, g⟩
    exact Fin.cases g h

theorem checked (o : Packet) (r : X.Results) (s : A.meaning.Result) :
    (A.extend X).PluginsHold o (A.insert X r s) ↔
      X.PluginsHold (A.original o) r ∧ A.meaning.Holds X.pg (A.statement o) s := by
  constructor
  · intro h
    exact ⟨fun p => h p.succ, h 0⟩
  · rintro ⟨h, g⟩
    exact Fin.cases g h

/-- Only new evidence can fail here. A conflict compares the actual
new return to the exact openings already returned by the old core. -/
def Failure (o : Packet) (e : I.Result) (s : A.meaning.Result) : Prop :=
  (∃ b, s = .inr b ∧ A.meaning.breaks (A.statement o) b) ∨
    ∃ v a c, e = .inl v ∧ (A.single X).Conflict o v (fun _ => s) a c

/-- Reuse an old explanation verbatim. Check the additional result on
its own and discharge its guard on that very same record. -/
theorem explain (k : I.Key) (o : Packet) (e : I.Result) (r : X.Results)
    (s : A.meaning.Result) (M : Fin L → Msg)
    (old : X.Explains k (A.original o) e r M)
    (bound : X.BoundTo k (A.original o)) (wire : A.Wiring X o)
    (guard : A.Guard X o M) (holds : A.meaning.Holds X.pg (A.statement o) s) :
    (A.extend X).Explains k o e (A.insert X r s) M ∨ A.Failure X o e s := by
  obtain ⟨adm, sat, v, rfl, core, encoded, verified, aligned, rel⟩ := old
  have matching : ∀ w, (Sum.inl v : I.Result) = .inl w → w.values = X.enc ∘ M := by
    intro w h
    exact Sum.inl.inj h ▸ encoded
  rcases (A.single X).of_admitted k o (.inl v) (fun _ => s) M adm (fun _ => guard)
      sat.1 bound (fun _ => wire) core (fun _ => holds) matching with ok | alt
  · obtain ⟨_, fresh, v', eq, _, _, _, agree, actual⟩ := ok
    cases Sum.inl.inj eq
    exact Or.inl ⟨adm, ⟨sat.1, Fin.cases (fresh.2 0) sat.2⟩, v, rfl, core, encoded,
      verified, Fin.cases (agree 0) aligned, Fin.cases (actual 0) rel⟩
  · right
    rcases alt with ⟨_,bad,_⟩ | ⟨_,b,eq,test⟩ | conflict
    · cases bad
    · exact Or.inl ⟨b,eq,test⟩
    · exact Or.inr conflict

/-- An old successful scan still works with the added slot. No new
forgery test, encoding test or old plugin hypothesis enters here. -/
theorem step (k : I.Key) (o : Packet) (e : I.Result) (r : X.Results)
    (s : A.meaning.Result) (log : List (Fin L → Msg))
    (old : X.Returned k (A.original o) e r log)
    (bound : X.BoundTo k (A.original o)) (wire : A.Wiring X o)
    (guard : ∀ M ∈ log, X.admits M → A.Guard X o M)
    (holds : A.meaning.Holds X.pg (A.statement o) s) :
    (A.extend X).Returned k o e (A.insert X r s) log ∨ A.Failure X o e s := by
  obtain ⟨v,M,hv,scan,mem,previous⟩ := old
  rcases A.explain X k o e r s M previous bound wire (guard M mem previous.1) holds with
    ok | bad
  · exact Or.inl ⟨v,M,hv,scan,mem,ok⟩
  · exact Or.inr bad

/-- Dropping the new return projects an enlarged explanation onto the
previous one, on exactly the same raw record. -/
theorem forget (k : I.Key) (o : Packet) (e : I.Result) (r : X.Results)
    (s : A.meaning.Result) (log : List (Fin L → Msg))
    (ok : (A.extend X).Returned k o e (A.insert X r s) log) :
    X.Returned k (A.original o) e r log := by
  obtain ⟨v,M,hv,scan,mem,adm,sat,w,hw,core,enc,auth,al,actual⟩ := ok
  exact ⟨v,M,hv,scan,mem,adm,⟨sat.1,fun p => sat.2 p.succ⟩,w,hw,core,enc,auth,
    fun p => al p.succ,fun p => actual p.succ⟩

/-- An intersection of the old and new wires identifies an actual
entry of the core opening list. Both *returned* opening lists give
the same message and blinder there, even at different offsets. -/
theorem overlap (k : I.Key) (o : Packet) (e : I.Result) (r : X.Results)
    (s : A.meaning.Result) (log : List (Fin L → Msg))
    (ok : (A.extend X).Returned k o e (A.insert X r s) log)
    (wire : A.Wiring X o) (p : Fin P) (i j b : ℕ)
    (fresh : (A.wire o)[i]? = some b)
    (old : (X.wire p (A.original o))[j]? = some b) :
    ∃ v a u x t y, e = .inl v ∧ v.ops[b]? = some a ∧
      s = .inl (u,x) ∧ r p = .inl (t,y) ∧ u[i]? = some a ∧ t[j]? = some a := by
  obtain ⟨_,_,_,_,_,_,_,v,rfl,core,_,_,aligned,_⟩ := ok
  obtain ⟨u,x,hu,eu,_⟩ := aligned 0
  obtain ⟨t,y,ht,et,_⟩ := aligned p.succ
  have bound : b < v.ops.length := by
    obtain ⟨opens,_⟩ := (show _ ∧ _ from core)
    exact opens.length_eq ▸ wire.1 b (List.mem_of_getElem? fresh)
  refine ⟨v,v.ops[b],u,x,t,y,rfl,List.getElem?_eq_getElem bound,hu,ht,?_,?_⟩
  · rw [eu, List.getElem?_map]
    change Option.map _ (A.wire o)[i]? = _
    rw [fresh, Option.map_some, List.getD_eq_getElem _ _ bound]
  · rw [et, List.getElem?_map]
    change Option.map _ (X.wire p (A.original o))[j]? = _
    rw [old, Option.map_some, List.getD_eq_getElem _ _ bound]

end Addition
end Socket.Credential.Frame
