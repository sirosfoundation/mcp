-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.IssuerTrial

/-! # Concrete reduction outputs for failure of an actual recovery

A conflict is a pair of full openings selected from the extractor's
public outputs. Its test is independent of the credential system.
The collision finder draws its own issuer and keeps its own raw log.
-/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable {Nonce : Type} (X : Pair I G Msg S)

def pluginOut (p : Fin P) :
    ExtOut Out Proof → Option (X.frame.Statement p × (X.frame.meaning p).Brk)
  | some (o,π) => match X.read o π p with
    | .inl _ => none
    | .inr b => some (X.frame.statement p o,b)
  | none => none

def PluginWin (p : Fin P) (r : ExtOut Out Proof) : Prop :=
  ∃ s b, X.pluginOut p r = some (s,b) ∧ (X.frame.meaning p).breaks s b

variable [Field F] [AddCommGroup G] [Module F G]

open Classical in
noncomputable def conflictOut : ExtOut Out Proof → Option ((F × F) × (F × F))
  | some (o,π) =>
    if h : ∃ v a c, X.core o (π 0) = .inl v ∧ X.frame.Conflict o v (X.read o π) a c then
      let g := Classical.choose_spec h
      some (Classical.choose g, Classical.choose (Classical.choose_spec g))
    else none
  | none => none

def ConflictWin (r : ExtOut Out Proof) : Prop :=
  ∃ a c, X.conflictOut r = some (a,c) ∧ PedRel X.frame.pg a c

def HasRecord (k : I.Key) (log : List (Fin L → Msg)) (r : ExtOut Out Proof) : Prop :=
  ∃ o π, r = some (o,π) ∧ X.frame.Returned k o (X.core o (π 0)) (X.read o π) log

/-- All five alternatives are scored on actual reduction outputs. -/
theorem alternatives [Inhabited Msg] (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (k : I.Key) (log : List (Fin L → Msg))
    (admission : ∀ M ∈ log, X.frame.admits M)
    (test : Out → Prop) (n : Nonce) (r : ExtOut Out Proof)
    (hit : X.Candidate binds test k n r) (miss : ¬ X.HasRecord k log r) :
    IsForgery I k (X.authOut r) (log.map fun M => X.frame.enc ∘ M) ∨
    IsFailure I k (X.failOut r) ∨ X.ConflictWin r ∨
    ((collOut X.frame.enc X.frame.disclosed log r).1 ≠
       (collOut X.frame.enc X.frame.disclosed log r).2 ∧
     X.frame.enc (collOut X.frame.enc X.frame.disclosed log r).1 =
       X.frame.enc (collOut X.frame.enc X.frame.disclosed log r).2) ∨
    ∃ p, X.PluginWin p r := by
  classical
  obtain ⟨o,π,rfl,ok,⟨pk,req,-⟩,pairs⟩ := hit
  rcases X.oneRecord binds sound k n o π log admission ok pk req pairs with
    ⟨-,-,yes⟩ | ⟨v,hv,valid,fresh⟩ | coll | ⟨b,hb,checked⟩ | ⟨p,b,hb,checked⟩ | conflict
  · exact (miss ⟨o,π,rfl,yes⟩).elim
  · exact .inl ⟨v.values,v.witness, by simp [authOut,hv],valid,fresh⟩
  · refine .inr (.inr (.inr (.inl ?_)))
    unfold Frame.Collision at coll
    simp only [collOut, dite_eq_left coll]
    exact (Classical.choose_spec (Classical.choose_spec coll).2).2
  · exact .inr (.inl ⟨b,by simp [failOut,hb],checked⟩)
  · exact .inr (.inr (.inr (.inr ⟨p,X.frame.statement p o,b,by simp [pluginOut,hb],checked⟩)))
  · refine .inr (.inr (.inl ?_))
    let g := Classical.choose_spec conflict
    let a := Classical.choose g
    let c := Classical.choose (Classical.choose_spec g)
    refine ⟨a,c,?_,?_⟩
    · simp only [conflictOut, dite_eq_left conflict]
      rfl
    · obtain ⟨_,_,_,_,_,_,_,_,_,rel⟩ :=
        (Classical.choose_spec (Classical.choose_spec g)).2
      exact rel

end Socket.Credential.Pair
