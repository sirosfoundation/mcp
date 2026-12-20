-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.HolderFrame

/-!
The challenger's deterministic report uses the first row matching the
holder and every encoded position. Any encoding discrepancy is exhibited
on that very row. Neither the core reader nor the plugin readers see the log.
-/
namespace Socket.Credential.Frame

variable {F G Msg Out H Row : Type} {L P : ℕ} {I : Scheme F L}
  [DecidableEq H] [DecidableEq F] (X : Frame I G Msg Out P)
  (subject : Row → H) (raw : Row → Fin L → Msg)
  (log : List Row) (who : I.Auth → H)

def holderPick (e : I.Result) : Option Row :=
  match e with
  | .inl v => HolderScan.scan subject raw (fun M => X.enc ∘ M) log
      (who v.witness) v.values
  | .inr _ => none

def Picked (e : I.Result) (v : Vector F L I.Auth) (a : Row) : Prop :=
  e = .inl v ∧ X.holderPick subject raw log who e = some a ∧
  a ∈ log ∧ subject a = who v.witness ∧ X.enc ∘ raw a = v.values

/-- Absence refers to the joint identifier, independently of the issuer reply. -/
def HolderFresh (k : I.Key) (e : I.Result) : Prop :=
  ∃ v, e = .inl v ∧ I.verifies k (I.domain (I.pk k)) v.values v.witness ∧
    (who v.witness, v.values) ∉ log.map (fun a => (subject a, X.enc ∘ raw a))

variable [DecidableEq Msg]

def disclosureBad (o : Out) (M : Fin L → Msg) : Option (Fin L × Msg) :=
  (X.disclosed o).find? fun q => decide (M q.1 ≠ q.2 ∧ X.enc (M q.1) = X.enc q.2)

def holderAlias (o : Out) (e : I.Result) : Option (Msg × Msg) := do
  let a ← X.holderPick subject raw log who e
  let q ← X.disclosureBad o (raw a)
  pure (raw a q.1, q.2)

def HolderAliased (o : Out) (e : I.Result) : Prop :=
  ∃ v a, X.Picked subject raw log who e v a ∧
    ∃ q ∈ X.disclosed o,
      X.holderAlias subject raw log who o e = some (raw a q.1,q.2) ∧
      raw a q.1 ≠ q.2 ∧ X.enc (raw a q.1) = X.enc q.2

theorem disclosureBad_some (o : Out) (M : Fin L → Msg)
    (existsBad : ∃ q ∈ X.disclosed o, M q.1 ≠ q.2 ∧ X.enc (M q.1) = X.enc q.2) :
    ∃ q ∈ X.disclosed o, X.disclosureBad o M = some q ∧
      M q.1 ≠ q.2 ∧ X.enc (M q.1) = X.enc q.2 := by
  unfold disclosureBad
  cases h : (X.disclosed o).find? (fun q =>
      decide (M q.1 ≠ q.2 ∧ X.enc (M q.1) = X.enc q.2)) with
  | none =>
    obtain ⟨q,hq,bad⟩ := existsBad
    have rejected := List.find?_eq_none.mp h q hq
    simp [bad] at rejected
  | some q =>
    have hit := List.find?_some h
    exact ⟨q,List.mem_of_find?_eq_some h,rfl,of_decide_eq_true hit⟩

variable [Field F] [AddCommGroup G] [Module F G]

def HolderDelivered (k : I.Key) (o : Out) (e : I.Result) (r : X.Results) : Prop :=
  ∃ v a, X.Picked subject raw log who e v a ∧ X.Explains k o e r (raw a)

/-- Invoke the holder theorem on the actual first hit only. This avoids
  reporting an alias from a different row in a log containing duplicates. -/
theorem vector_attribution (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (logged : ∀ a ∈ log, X.admits (raw a))
    (link : ∀ M, X.admits M → X.Linked M o)
    (bound : X.BoundTo k o) (w : X.Wired o)
    (hc : X.CoreHolds k o e) (hp : X.PluginsHold o r) :
    X.HolderDelivered subject raw log who k o e r ∨
    X.HolderFresh subject raw log who k e ∨
    X.HolderAliased subject raw log who o e ∨
    X.Alternative k o e r := by
  rcases X.conditional k o e r bound w hc hp with ⟨v,rfl,vc,auth,_⟩ | alt
  · cases h : HolderScan.scan subject raw (fun M => X.enc ∘ M) log
        (who v.witness) v.values with
    | none =>
      exact .inr (.inl ⟨v,rfl,auth,
        (HolderScan.scan_none subject raw (fun M => X.enc ∘ M) log _ _).mp h⟩)
    | some a =>
      obtain ⟨mem,subj,vals⟩ := HolderScan.scan_some subject raw
        (fun M => X.enc ∘ M) log (who v.witness) v.values h
      have selected : X.Picked subject raw log who (.inl v) v a :=
        ⟨rfl,h,mem,subj,vals⟩
      have adm : ∀ b ∈ [a], X.admits (raw b) := by
        intro b hb
        rw [List.mem_singleton.mp hb]
        exact logged _ mem
      rcases X.holder_attribution subject raw [a] who k o v r adm link bound w vc hp with
          ⟨b,_,hb,_,_,ok⟩ | ⟨_,fresh⟩ | ⟨M,hm,bad⟩ | alt
      · rw [List.mem_singleton.mp hb] at ok
        exact .inl ⟨v,a,selected,ok⟩
      · exact False.elim (fresh (List.mem_map.mpr
          ⟨a,List.mem_singleton_self _,Prod.ext subj vals⟩))
      · unfold HolderScan.forHolder at hm
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hm
        rw [List.mem_singleton.mp (List.mem_filter.mp hb).1] at bad
        obtain ⟨q,hq,got,diff,eq⟩ := X.disclosureBad_some o (raw a) bad
        refine .inr (.inr (.inl ⟨v,a,selected,q,hq,?_,diff,eq⟩))
        simp [holderAlias,selected.2.1,got]
      · exact .inr (.inr (.inr alt))
  · exact .inr (.inr (.inr alt))

end Socket.Credential.Frame
