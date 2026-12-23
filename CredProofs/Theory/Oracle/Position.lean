import CredProofs.Theory.Oracle.Tape
import CredProofs.Theory.Oracle.Lines

/-! §V.B. All roles at one position share its queried address, even when the response changes. -/
namespace CredProofs.Theory.Oracle.Position
open OracleComp ENNReal Model Primitives

open Model.Replay
noncomputable section
variable {A W : Type} {o : Primitives.Oracle A W} (r : Replay A W o)
open scoped Classical
variable (x : r.Context) (w : r.Words) (i : Fin r.M) (j : Fin (r.q+r.M))

def eligible : Prop :=
  r.accepts x (r.run x w) ∧ x.1.table (r.address (r.run x w).1 i) = none ∧
  r.location (r.run x w) i = some j

def hit (v : W) : Bool :=
  let z := r.run x (Function.update w j v)
  decide (r.location z i = some j ∧ r.checked x z i)

def localSet [Fintype W] : Finset W := Finset.univ.filter (hit r x w i j · = true)

theorem location_first (z : r.Run) (h : r.location z i = some j) :
    r.firstAt z (r.address z.1 i) j := by
  unfold location at h
  rw [← List.ofFn_id,List.find?_ofFn_eq_some] at h
  obtain ⟨eq,a,ha,earlier⟩ := h
  change a = j at ha
  subst a
  exact ⟨of_decide_eq_true eq,fun k hk e => earlier k hk (decide_eq_true e)⟩

theorem has_position (faith : r.faithful) (hx : possible r.contexts x) :
    ∃ k, r.location (r.run x w) i = some k := by
  cases h : r.location (r.run x w) i with
  | none =>
    rw [location,List.find?_eq_none] at h
    exact False.elim (h _ (List.mem_finRange (Fin.natAdd r.q i))
      (decide_eq_true ((faith x hx w).2.1 i)))
  | some k => exact ⟨k,rfl⟩

theorem stable (faith : r.faithful) (hx : possible r.contexts x) (v : W) :
    (r.run x (Function.update w j v)).2.1 j = (r.run x w).2.1 j :=
  (faith x hx w).2.2.2 j _ fun _ hk => (Function.update_of_ne hk.ne _ w).symm

theorem address (faith : r.faithful) (hx : possible r.contexts x) (v : W)
    (h : r.location (r.run x (Function.update w j v)) i = some j) :
    (r.run x w).2.1 j = some (r.address (r.run x (Function.update w j v)).1 i) :=
  (stable r x w j faith hx v).symm.trans (location_first r i j _ h).1

theorem centre [Fintype W] (h : eligible r x w i j) : w j ∈ localSet r x w i j := by
  simp [localSet,hit,h.2.2,h.1.2 i]

theorem same [Fintype W] (v : W) :
    localSet r x (Function.update w j v) i j = localSet r x w i j := by
  simp [localSet,hit,Function.update_idem]

variable [Fintype W] [Fintype r.Nonce] (b : Budget)

theorem multiplicity (layout : r.layout b) (faith : r.faithful) (hx : possible r.contexts x) :
    {i | ∃ v, eligible r x (Function.update w j v) i j}.ncard ≤ b.multiplicity := by
  have count := layout.2.2.2.2.2.1
  cases h : (r.run x w).2.1 j with
  | none =>
    have e : {i | ∃ v, eligible r x (Function.update w j v) i j} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro i ⟨v,hv⟩
      have hh := address r x w i j faith hx v hv.2.2
      rw [h] at hh
      cases hh
    simp [e]
  | some a =>
    obtain ⟨l,len,all⟩ := count a
    refine (Set.ncard_le_ncard (t := (l.toFinset : Set (Fin r.M))) ?_).trans ?_
    · rintro i ⟨v,hv⟩
      have hh := address r x w i j faith hx v hv.2.2
      rw [h] at hh
      exact List.mem_toFinset.mpr (all i ⟨_,(Option.some.inj hh).symm⟩)
    · rw [Set.ncard_coe_finset]
      exact (List.toFinset_card_le l).trans len

theorem pair (layout : r.layout b) (faith : r.faithful) (hx : possible r.contexts x)
    (h : eligible r x w i j) (v : W) (localOk : hit r x w i j v = true)
    (comp : r.compatible i (w j) v) :
    r.partner x (r.run x w) i (r.run x (Function.update w j v)) := by
  let z := r.run x (Function.update w j v)
  have both : r.location z i = some j ∧ r.checked x z i := of_decide_eq_true localOk
  have orig := location_first r i j _ h.2.2
  have eq : r.address (r.run x w).1 i = r.address z.1 i :=
    Option.some.inj (orig.1.symm.trans (address r x w i j faith hx v both.1))
  have prior : x.1.table (r.address z.1 i) = none := eq ▸ h.2.1
  have reply := (faith x hx (Function.update w j v)).2.2.1 _ j prior
    (location_first r i j z both.1)
  rw [Function.update_self] at reply
  exact ⟨h.1.2 i,both.2,eq,layout.2.2.2.2.2.2.2.2 _ _ _ eq,
    w j,v,(faith x hx w).2.2.1 _ j h.2.1 orig,reply,comp⟩

end

end CredProofs.Theory.Oracle.Position
