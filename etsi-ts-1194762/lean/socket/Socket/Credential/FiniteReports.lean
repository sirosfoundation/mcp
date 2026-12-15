-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PublicProbability

/-! # Finite reporting algorithms for the two existential failure tests

The Pedersen algorithm checks only pairs of returned openings at wired
positions and the corresponding public commitment lists. The encoding
algorithm compares disclosed values with a locally maintained successful
issuer log. The selected evidence can differ from a choice-based selector.
The winning events coincide pointwise, including malformed returns. -/

namespace Socket.Credential.Pair

open Star OracleComp OracleSpec ENNReal

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  (X : Pair I G Msg S)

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

def scanPedersen : ExtOut Out Proof → Option OpenPair
  | none => none
  | some (o,π) => match X.core o (π 0) with
    | .inr _ => none
    | .inl v => (X.recordedPairs o v (X.read o π)).head?

theorem scanPedersen_win (ext : ExtOut Out Proof) :
    (∃ a c, X.scanPedersen ext = some (a,c) ∧ PedRel X.frame.pg a c) ↔ X.ConflictWin ext := by
  classical
  rcases ext with _ | ⟨o,π⟩
  · simp [scanPedersen,ConflictWin,conflictOut]
  let test := ∃ v a c, X.core o (π 0) = .inl v ∧ X.frame.Conflict o v (X.read o π) a c
  have old : X.ConflictWin (some (o,π)) ↔ test := by
    by_cases h : test
    · refine iff_of_true ?_ h
      unfold test at h
      let g := Classical.choose_spec h
      refine ⟨Classical.choose g,Classical.choose (Classical.choose_spec g),?_,?_⟩
      · simp only [conflictOut, dite_eq_left h]
      · obtain ⟨_,_,_,_,_,_,_,_,_,rel⟩ := (Classical.choose_spec (Classical.choose_spec g)).2
        exact rel
    · refine iff_of_false ?_ h
      unfold test at h
      simp only [ConflictWin,conflictOut,dite_eq_right h]
      rintro ⟨_,_,e,_⟩
      contradiction
  rw [old]
  unfold test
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

def scanEncoding (log : List (Fin L → Msg)) : ExtOut Out Proof → Msg × Msg
  | none => (default,default)
  | some (o,_) =>
    ((X.rawPairs o log).find? fun y => decide (y.1 ≠ y.2 ∧ X.frame.enc y.1 = X.frame.enc y.2)).getD
      (default,default)

def EncWin (y : Msg × Msg) : Prop := y.1 ≠ y.2 ∧ X.frame.enc y.1 = X.frame.enc y.2

theorem scanEncoding_win (log : List (Fin L → Msg)) (ext : ExtOut Out Proof) :
    X.EncWin (X.scanEncoding log ext) ↔ X.EncWin (collOut X.frame.enc X.frame.disclosed log ext) := by
  classical
  rcases ext with _ | ⟨o,π⟩
  · simp [EncWin,scanEncoding,collOut]
  let f := fun y : Msg × Msg => decide (y.1 ≠ y.2 ∧ X.frame.enc y.1 = X.frame.enc y.2)
  have old : X.EncWin (collOut X.frame.enc X.frame.disclosed log (some (o,π))) ↔
      X.frame.Collision o log := by
    unfold Frame.Collision
    simp only [collOut]
    split
    next h => exact iff_of_true (Classical.choose_spec (Classical.choose_spec h).2).2 h
    next h => exact iff_of_false (fun g => g.1 rfl) h
  rw [old]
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

section Reductions
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G]
  [DecidableEq Msg] [Inhabited Msg] {Nonce R₁ R₂ : Type} [SampleableType Nonce]
  (J : Issuance I R₁ R₂) (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

/-- Replace both choice-based projections. The local reductions simulate
their own issuance. They read no private state of a challenger. -/
noncomputable def scannedReductions : ℝ≥0∞ :=
  forgeAdv J (X.forger A q₂) + failAdv J (X.reporter A q₂) +
    pedAdv X.frame.pg ((fun z => X.scanPedersen z.1.2.2.2) <$> X.recovery J A q₂) +
    encAdv X.frame.enc ((fun z => X.scanEncoding z.1.2.1 z.1.2.2.2) <$> X.recovery J A q₂) +
    ∑ p, X.plugAdv p (X.plugReporter J A q₂ p)

/-- The success events agree for each trace. This is a finite-search
refinement, with no assertion about the running time of the callbacks. -/
theorem scannedReductions_eq :
    X.scannedReductions J A q₂ = X.reductions J A q₂ := by
  have ped (ext : ExtOut Out Proof) :
      (∃ a b, X.scanPedersen ext = some (a,b) ∧ PedRel X.frame.pg a b) ↔
      ∃ a b, X.conflictOut ext = some (a,b) ∧ PedRel X.frame.pg a b := X.scanPedersen_win ext
  have enc (log : List (Fin L → Msg)) (ext : ExtOut Out Proof) :
      let a := X.scanEncoding log ext
      let b := collOut X.frame.enc X.frame.disclosed log ext
      (a.1 ≠ a.2 ∧ X.frame.enc a.1 = X.frame.enc a.2) ↔
      (b.1 ≠ b.2 ∧ X.frame.enc b.1 = X.frame.enc b.2) := X.scanEncoding_win log ext
  simp only [scannedReductions,reductions,pedAdv,encAdv,relater,collider,prEvent_map,ped,enc]

end Reductions
end Socket.Credential.Pair
