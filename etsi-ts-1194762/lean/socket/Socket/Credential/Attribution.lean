-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Agreement

/-! # One raw record for the retained original

Use the issuer's plugin promise only after agreement of both coordinates.
The log transition uses a first match on the entire encoded vector. -/

namespace Socket.Credential.Frame
variable {F G Msg Out : Type} {L P : ℕ} {I : Scheme F L}
  [Field F] [AddCommGroup G] [Module F G] (X : Frame I G Msg Out P)

/-- Raw equality on disclosures and all plugin witnesses, on the actual
ordered openings. A record is not an issuer signature. -/
def Explains (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (M : Fin L → Msg) : Prop :=
  X.admits M ∧ X.Satisfies M o ∧
  ∃ v, e = .inl v ∧ X.CoreHolds k o e ∧ v.values = X.enc ∘ M ∧
    I.verifies k (I.domain (I.pk k)) v.values v.witness ∧ X.Aligned o v r ∧
    ∀ p, ∃ ops w, r p = .inl (ops,w) ∧ (X.meaning p).rel (X.statement p o) ops w

/-- An admitted raw explanation supplied separately from verification.
No signature or issuance oracle is involved in this conditional step. -/
theorem of_admitted (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (M : Fin L → Msg) (adm : X.admits M) (linked : X.Linked M o)
    (discl : ∀ a ∈ X.disclosed o, M a.1 = a.2)
    (bound : X.BoundTo k o) (w : X.Wired o)
    (hc : X.CoreHolds k o e) (hp : X.PluginsHold o r)
    (matchesVector : ∀ v, e = .inl v → v.values = X.enc ∘ M) :
    X.Explains k o e r M ∨ X.Alternative k o e r := by
  rcases X.conditional k o e r bound w hc hp with ⟨v,hv,_,auth,aligned⟩ | alt
  · have eq := matchesVector v hv
    have plugins : ∀ p, ∃ ops y, r p = .inl (ops,y) ∧
        ops.map (fun x => some x.1) = (X.wire p o).map
          (fun b => ((X.indices o)[b]?).map (X.enc ∘ M)) ∧
        List.Forall₂ (Opens X.pg) ((X.meaning p).commits (X.statement p o)) ops ∧
        (X.meaning p).rel (X.statement p o) ops y := by
      intro p
      obtain ⟨ops,y,out,_,vals,openings,rel⟩ := aligned p
      rw [eq] at vals
      refine ⟨ops,y,out,vals,openings,rel ?_⟩
      have h := linked p
      have ve := congrArg (List.filterMap id) vals
      simp only [List.filterMap_map,Function.id_comp] at ve
      rw [← List.filterMap_eq_map]
      exact (congrArg ((X.meaning p).iss (X.statement p o)) ve).mpr h
    refine Or.inl ⟨adm,⟨discl,fun p => ?_⟩,v,hv,hc,eq,auth,aligned,fun p => ?_⟩
    · obtain ⟨ops,y,_,vals,opens,rel⟩ := plugins p
      exact ⟨ops,y,vals,opens,rel⟩
    · obtain ⟨ops,y,out,_,_,rel⟩ := plugins p
      exact ⟨ops,y,out,rel⟩
  · exact Or.inr alt

open Classical in
/-- Select on the public encoding alone. -/
noncomputable def scan (log : List (Fin L → Msg)) (m : Fin L → F) :=
  log.find? fun M => decide (X.enc ∘ M = m)

def Forgery (k : I.Key) (log : List (Fin L → Msg)) (e : I.Result) : Prop :=
  ∃ v, e = .inl v ∧ I.verifies k (I.domain (I.pk k)) v.values v.witness ∧
    v.values ∉ log.map (fun M => X.enc ∘ M)

def Collision (o : Out) (log : List (Fin L → Msg)) : Prop :=
  ∃ M ∈ log, ∃ a ∈ X.disclosed o, M a.1 ≠ a.2 ∧ X.enc (M a.1) = X.enc a.2

def Returned (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (log : List (Fin L → Msg)) : Prop :=
  ∃ v M, e = .inl v ∧ X.scan log v.values = some M ∧ M ∈ log ∧ X.Explains k o e r M

/-- The scan is separate from authentication. No successful match, vector
uniqueness, global encoding injectivity or log nonemptiness is required. -/
theorem attribution (k : I.Key) (o : Out) (e : I.Result) (r : X.Results)
    (log : List (Fin L → Msg)) (logged : ∀ M ∈ log, X.admits M)
    (link : ∀ M, X.admits M → X.Linked M o)
    (bound : X.BoundTo k o) (w : X.Wired o)
    (hc : X.CoreHolds k o e) (hp : X.PluginsHold o r) :
    X.Returned k o e r log ∨ X.Forgery k log e ∨ X.Collision o log ∨ X.Alternative k o e r := by
  classical
  rcases X.conditional k o e r bound w hc hp with ⟨v,hv,vc,auth,_⟩ | alt
  · cases h : X.scan log v.values with
    | none =>
      refine Or.inr (Or.inl ⟨v,hv,auth,?_⟩)
      rintro mem
      obtain ⟨M,hm,eq⟩ := List.mem_map.mp mem
      unfold scan at h
      have n := List.find?_eq_none.mp h M hm
      simp [eq] at n
    | some M =>
      have mem : M ∈ log := List.mem_of_find?_eq_some h
      have matchM : X.enc ∘ M = v.values := by
        have yes := List.find?_some (p := fun m => decide (X.enc ∘ m = v.values)) (l := log) h
        exact of_decide_eq_true yes
      by_cases good : ∀ a ∈ X.disclosed o, M a.1 = a.2
      · have adm := logged M mem
        rcases X.of_admitted k o e r M adm (link M adm) good bound w hc hp
            (fun v' h' => by rw [Sum.inl.inj (h'.symm.trans hv), matchM]) with ok | alt
        · exact Or.inl ⟨v,M,hv,h,mem,ok⟩
        · exact Or.inr (Or.inr (Or.inr alt))
      · push Not at good
        obtain ⟨a,da,diff⟩ := good
        obtain ⟨_,_,disclosed,_⟩ := (show _ ∧ _ ∧ _ ∧ _ from vc)
        have eq := disclosed a da
        rw [← matchM] at eq
        exact Or.inr (Or.inr (Or.inl ⟨M,mem,a,da,diff,eq⟩))
  · exact Or.inr (Or.inr (Or.inr alt))

end Socket.Credential.Frame
