import CredProofs.Theory.Oracle.First

/-! §V.B. The initial word belongs to the incompatible set. Count a failed first acceptance once, without retrying. -/
namespace CredProofs.Theory.Oracle.Compatible
open OracleComp ENNReal Model Primitives

open Model.Replay
noncomputable section
variable {A W : Type} {o : Primitives.Oracle A W} (r : Replay A W o)
open scoped Classical
variable (x : r.Context) (w : r.Words) (i : Fin r.M) (j : Fin (r.q+r.M))
open Model.Trees.Star Position Lemmas.Probability.Expectation Lemmas.Probability.Shuffled
variable [Fintype W] (shuffle : W → Law (List W))
open First
variable [Fintype r.Nonce] (b : Budget)

theorem found (layout : r.layout b) (faith : r.faithful) (hx : possible r.contexts x)
    (ready : eligible r x w i j) (l : List W)
    (existsHit : ∃ v ∈ l, hit r x w i j v = true)
    (ok : ∀ v ∈ l, hit r x w i j v = true → r.compatible i (w j) v) :
    succeeds (r.partner x (r.run x w) i) (r.search x w i j l).1 := by
  induction l with
  | nil => simp at existsHit
  | cons a l ih =>
    rw [search]
    split
    · rename_i h
      have hh : hit r x w i j a = true := decide_eq_true h
      have hc := ok a List.mem_cons_self hh
      rw [ite_eq_left hc]
      exact ⟨_,rfl,pair r x w i j b layout faith hx ready a hh hc⟩
    · rename_i h
      have tail : ∃ v ∈ l, hit r x w i j v = true := by
        obtain ⟨v,hv,good⟩ := existsHit
        rcases List.mem_cons.mp hv with rfl|hv
        · exact False.elim (h (of_decide_eq_true good))
        exact ⟨v,hv,good⟩
      exact ih tail (fun v hv => ok v (List.mem_cons_of_mem _ hv))

theorem failure (law : Replay.randomOrder shuffle) (layout : r.layout b)
    (faith : r.faithful) (hx : possible r.contexts x) (ready : eligible r x w i j) :
    probability (r.find shuffle x w i)
        (fun z => ¬ succeeds (r.partner x (r.run x w) i) z.1) ≤
      (b.width : Cost) / (localSet r x w i j).card := by
  let g := (pool (w j)).countP (hit r x w i j)
  let good := localSet r x w i j
  let bad := (good.erase (w j)).filter fun v => ¬ r.compatible i (w j) v
  obtain ⟨l,len,all⟩ := layout.2.2.2.2.2.2.1 i (w j)
  have hc : w j ∈ good := centre r x w i j ready
  have count : g + 1 = good.card := shift r x w i j ready
  have width : bad.card + 1 ≤ b.width := by
    have mem : w j ∈ l.toFinset :=
      List.mem_toFinset.mpr (all _ (layout.2.2.2.2.2.2.2.1 i (w j)))
    have sub : bad ⊆ l.toFinset.erase (w j) := by
      intro v hv
      have h := Finset.mem_filter.mp hv
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp h.1).1,List.mem_toFinset.mpr (all _ h.2)⟩
    exact (Nat.add_le_add_right (Finset.card_le_card sub) 1).trans
      ((Finset.card_erase_add_one mem).le.trans ((List.toFinset_card_le l).trans len))
  have card : bad.card ≤ g := by
    have h := Finset.card_le_card (Finset.filter_subset (fun v => ¬ r.compatible i (w j) v)
      (good.erase (w j)))
    rwa [Finset.card_erase_of_mem hc,← count,Nat.add_sub_cancel] at h
  rw [← shift r x w i j ready]
  by_cases hg : g = 0
  · have hb : 1 ≤ b.width := by omega
    change _ ≤ (b.width : Cost) / (g + 1 : Nat)
    rw [hg,Nat.zero_add,Nat.cast_one,div_one]
    exact (prEvent_le_one _).trans (by exact_mod_cast hb)
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr hg
  unfold probability
  rw [(active r x w i j shuffle law ready).prEvent_eq,prEvent_map]
  let draw := poolDraw r x w i j
  have err (d : List W) (hd : d ∈ support draw)
      (h : ¬ succeeds (r.partner x (r.run x w) i) (r.search x w i j d).1) :
      ∃ v ∈ bad, v ∈ d := by
    have cnt : d.countP (hit r x w i j) = 1 :=
      (ProbComp.countP_of_mem_support_drawUntil _ _ _ _ rfl d hd).trans (min_eq_left hg1)
    by_contra miss
    apply h
    apply found r x w i j b layout faith hx ready d (List.countP_pos_iff.mp cnt.ge)
    intro v hv hitV
    by_contra fail
    have ne := mem_pool.mp (ProbComp.mem_of_mem_support_drawUntil _ _ _ _ rfl d hd v hv)
    exact miss ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
      ⟨ne,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hitV⟩⟩,fail⟩,hv⟩
  have one (v : W) (hv : v ∈ bad) :
      Pr{let d ← draw}[v ∈ d] ≤ (g : Cost)⁻¹ := by
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp (Finset.mem_filter.mp hv).1
    have goodV := (Finset.mem_filter.mp mem).2
    let : MeasurableSpace (List W) := ⊤
    rw [prEvent_eq_evalDist_of_discrete]
    have h := ProbComp.evalDist_mem_drawUntil_mul_countP (hit r x w i j) 1 (pool (w j))
      (Finset.nodup_toList _) (mem_pool.mpr ne) goodV
    rw [min_eq_left hg1,Nat.cast_one] at h
    exact (ENNReal.eq_inv_of_mul_eq_one_left h).le
  exact (prEvent_mono_of_support _ _ _ err).trans
    ((prEvent_exists_finset_le_card_mul bad draw _ one).trans (Lines.ratio_le_of_card hg1 card width))

end

end CredProofs.Theory.Oracle.Compatible
