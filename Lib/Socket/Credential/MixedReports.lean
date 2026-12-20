-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedClients

/-! # Finite scans of mixed local evidence

The finite reports use the same tests as `Socket.Credential.FiniteReports` on
the actual mixed-layout witnesses. No choice of a second extraction
or access to an external signing log is required. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star

variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
variable {Nonce : Type}
variable (X : Mixed (P := P) I G Msg S)

def pluginOut (p : Fin P) :
    X.Ext → Option (X.frame.Statement p × (X.frame.meaning p).Brk)
  | some (o,π) => match X.read o π p with
    | .inl _ => none
    | .inr b => some (X.frame.statement p o,b)
  | none => none

def PluginWin (p : Fin P) (r : X.Ext) : Prop :=
  ∃ s b, X.pluginOut p r = some (s,b) ∧ (X.frame.meaning p).breaks s b

section Pedersen
variable [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G]

local notation "OpenPair" => (F × F) × (F × F)

private def validPair (D : List G) (a c : F × F) : Bool :=
  decide (a ≠ c ∧ (a.1 - c.1) • X.frame.pg.Y0 + (a.2 - c.2) • X.frame.pg.Y1 = 0) &&
  D.any fun d => decide (d = a.1 • X.frame.pg.Y0 + a.2 • X.frame.pg.Y1 ∧
    d = c.1 • X.frame.pg.Y0 + c.2 • X.frame.pg.Y1)

private theorem validPair_iff (D : List G) (a c : F × F) :
    X.validPair D a c = true ↔
      ∃ d ∈ D, Opens X.frame.pg d a ∧ Opens X.frame.pg d c ∧ PedRel X.frame.pg a c := by
  simp only [validPair, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨rel,d,mem,op₁,op₂⟩
    exact ⟨d,mem,op₁,op₂,rel⟩
  · rintro ⟨d,mem,op₁,op₂,rel⟩
    exact ⟨rel,d,mem,op₁,op₂⟩

/-- Only examine pairs taken from the plugin return and the corresponding
core opening. Test the commitment list even on malformed transcripts. -/
def recordedPairs (o : Out) (v : Vector F L I.Auth) (r : X.frame.Results) : List OpenPair :=
  (List.finRange P).flatMap fun p =>
    match r p with
    | .inr _ => []
    | .inl (ops,_) =>
      (ops.zip ((X.frame.wire p o).map fun b => v.ops.getD b (0,0))).filter fun y =>
        X.validPair ((X.frame.meaning p).commits (X.frame.statement p o)) y.1 y.2

theorem mem_recordedPairs (o : Out) (v : Vector F L I.Auth) (r : X.frame.Results) (a c : F × F) :
    (a,c) ∈ X.recordedPairs o v r ↔ X.frame.Conflict o v r a c := by
  rw [recordedPairs,List.mem_flatMap]
  constructor
  · rintro ⟨p,_,h⟩
    cases hp : r p with
    | inr _ => simp [hp] at h
    | inl z =>
      obtain ⟨ops,w⟩ := z
      simp only [hp,List.mem_filter] at h
      exact ⟨p,ops,w,hp,h.1,(X.validPair_iff _ _ _).mp h.2⟩
  · rintro ⟨p,ops,w,hp,hz,rel⟩
    refine ⟨p,List.mem_finRange _,?_⟩
    simp only [hp,List.mem_filter]
    exact ⟨hz,(X.validPair_iff _ _ _).mpr rel⟩

/-- The zipper contributes at most one candidate per wire. Testing
each candidate also takes a scan of that plugin's commitment list. -/
theorem recordedPairs_length (o : Out) (v : Vector F L I.Auth) (r : X.frame.Results) :
    (X.recordedPairs o v r).length ≤
      ((List.finRange P).map (fun p => (X.frame.wire p o).length)).sum := by
  rw [recordedPairs,List.length_flatMap]
  apply List.sum_le_sum
  intro p _
  cases hp : r p with
  | inr _ => exact Nat.zero_le _
  | inl z =>
    obtain ⟨ops,w⟩ := z
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_zip,List.length_map]
    exact min_le_right _ _

def scanPedersen : X.Ext → Option OpenPair
  | none => none
  | some (o,π) => match X.core o (π 0) with
    | .inr _ => none
    | .inl v => (X.recordedPairs o v (X.read o π)).head?


def ConflictWin (r : X.Ext) : Prop :=
  ∃ a c, X.scanPedersen r = some (a,c) ∧ PedRel X.frame.pg a c

theorem scanPedersen_win (o : Out) (π : ∀ i, (X.layout.proof i).Wit S) :
    X.ConflictWin (some (o,π)) ↔
      ∃ v a c, X.core o (π 0) = .inl v ∧ X.frame.Conflict o v (X.read o π) a c := by
  unfold ConflictWin
  cases hc : X.core o (π 0) with
  | inr _ => simp [scanPedersen,hc]
  | inl v =>
    simp only [scanPedersen,hc,Sum.inl.injEq]
    constructor
    · rintro ⟨a,c,head,_⟩
      exact ⟨v,a,c,rfl,(X.mem_recordedPairs _ _ _ _ _).mp (List.mem_of_mem_head? head)⟩
    · rintro ⟨w,a,c,eq,h⟩
      subst w
      have mem := (X.mem_recordedPairs o v (X.read o π) a c).mpr h
      cases list : X.recordedPairs o v (X.read o π) with
      | nil => simp [list] at mem
      | cons y ys =>
        obtain ⟨e,b⟩ := y
        have first : (e,b) ∈ X.recordedPairs o v (X.read o π) := by rw [list]; exact List.mem_cons_self
        obtain ⟨_,_,_,_,_,_,_,_,_,rel⟩ := (X.mem_recordedPairs _ _ _ _ _).mp first
        exact ⟨e,b,rfl,rel⟩

end Pedersen

section Encoding

def rawPairs (o : Out) (log : List (Fin L → Msg)) : List (Msg × Msg) :=
  log.flatMap fun m => (X.frame.disclosed o).map fun a => (m a.1,a.2)

theorem rawPairs_length (o : Out) (log : List (Fin L → Msg)) :
    (X.rawPairs o log).length = log.length * (X.frame.disclosed o).length := by
  induction log with
  | nil => simp [rawPairs]
  | cons m ms ih =>
    unfold rawPairs at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,one_mul,add_comm]

variable [DecidableEq Msg] [DecidableEq F] [Inhabited Msg]

def scanEncoding (log : List (Fin L → Msg)) : X.Ext → Msg × Msg
  | none => (default,default)
  | some (o,_) =>
    ((X.rawPairs o log).find? fun y => decide (y.1 ≠ y.2 ∧ X.frame.enc y.1 = X.frame.enc y.2)).getD
      (default,default)

def EncWin (y : Msg × Msg) : Prop := y.1 ≠ y.2 ∧ X.frame.enc y.1 = X.frame.enc y.2

theorem scanEncoding_win (log : List (Fin L → Msg))
    (o : Out) (π : ∀ i, (X.layout.proof i).Wit S) :
    X.EncWin (X.scanEncoding log (some (o,π))) ↔ X.frame.Collision o log := by
  let f := fun y : Msg × Msg => decide (y.1 ≠ y.2 ∧ X.frame.enc y.1 = X.frame.enc y.2)
  change X.EncWin (((X.rawPairs o log).find? f).getD (default,default)) ↔ _
  cases search : (X.rawPairs o log).find? f with
  | some y =>
    obtain ⟨m,hm,sub⟩ := List.mem_flatMap.mp (List.mem_of_find?_eq_some search)
    obtain ⟨a,ha,hy⟩ := List.mem_map.mp sub
    have ok := List.find?_some search
    unfold f at ok
    have wins := of_decide_eq_true ok
    subst y
    exact iff_of_true wins ⟨m,hm,a,ha,wins⟩
  | none =>
    refine iff_of_false (fun g => g.1 rfl) ?_
    rintro ⟨m,hm,a,ha,w⟩
    exact List.find?_eq_none.mp search (m a.1,a.2)
      (List.mem_flatMap.mpr ⟨m,hm,List.mem_map.mpr ⟨a,ha,rfl⟩⟩) (decide_eq_true w)

end Encoding

variable [Field F] [AddCommGroup G] [Module F G] [Inhabited Msg]
    [DecidableEq F] [DecidableEq G] [DecidableEq Msg]

/-- Every alternative supplies an actual winning output of one of
the clients, on that same run and the log of its successful replies. -/
theorem alternatives (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) (k : I.Key) (log : List (Fin L → Msg))
    (admission : ∀ m ∈ log, X.frame.admits m) (n : Nonce) (r : X.Ext)
    (hit : X.Candidate binds k n r) (miss : ¬ X.HasRecord k log r) :
    Pair.IsForgery I k (X.authOut r) (log.map fun m => X.frame.enc ∘ m) ∨
    Pair.IsFailure I k (X.failOut r) ∨ X.ConflictWin r ∨
    X.EncWin (X.scanEncoding log r) ∨ ∃ p, X.PluginWin p r := by
  obtain ⟨o,π,rfl,ok,pk,req,pairs⟩ := hit
  rcases X.oneRecord binds sound k n o π log admission ok pk req pairs with
    ⟨-,-,yes⟩ | ⟨v,hv,valid,fresh⟩ | coll | ⟨b,hb,checked⟩ | ⟨p,b,hb,checked⟩ | conflict
  · exact (miss ⟨o,π,rfl,yes⟩).elim
  · exact .inl ⟨v.values,v.witness, by simp [authOut,hv],valid,fresh⟩
  · exact .inr (.inr (.inr (.inl ((X.scanEncoding_win log o π).mpr coll))))
  · exact .inr (.inl ⟨b,by simp [failOut,hb],checked⟩)
  · exact .inr (.inr (.inr (.inr ⟨p,X.frame.statement p o,b,by simp [pluginOut,hb],checked⟩)))
  · exact .inr (.inr (.inl ((X.scanPedersen_win o π).mpr conflict)))

end Socket.Credential.Mixed
