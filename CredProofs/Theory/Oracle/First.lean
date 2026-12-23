import CredProofs.Theory.Oracle.Position
import CredProofs.Lemmas.Probability.Events

/-! §V.B. Read a random ordering only up to the first local acceptance. Incompatibility at that point ends the search. -/
namespace CredProofs.Theory.Oracle.First
open OracleComp ENNReal Model Primitives

open Model.Replay
noncomputable section
variable {A W : Type} {o : Primitives.Oracle A W} (r : Replay A W o)
open scoped Classical
variable (x : r.Context) (w : r.Words) (i : Fin r.M) (j : Fin (r.q+r.M))
open Model.Trees.Star Position Lemmas.Probability.Expectation Lemmas.Probability.Shuffled
variable [Fintype W] (shuffle : W → Law (List W))

theorem shuffle_eq (law : Replay.randomOrder shuffle) (a : W) :
    shuffle a =ᵈ deck (pool a) := by
  have nd : (pool a).Nodup := Finset.nodup_toList _
  refine unique _ _ ?_ (law a).2 (uniform nd)
  intro xs
  rw [(law a).1,perm nd]
  constructor
  · rintro ⟨hx,h⟩
    exact (List.perm_ext_iff_of_nodup hx nd).mpr fun y => (h y).trans mem_pool.symm
  · intro h
    exact ⟨h.nodup_iff.mpr nd,fun y => h.mem_iff.trans mem_pool⟩

omit [Fintype W] in
theorem stop (pre : List W) (v : W) (tail : List W) (h : hit r x w i j v = true) :
    r.search x w i j (pre ++ v :: tail) = r.search x w i j (pre ++ [v]) := by
  unfold hit at h
  simp only [decide_eq_true_eq] at h
  induction pre with
  | nil => simp [search,h]
  | cons a pre ih => simp only [List.cons_append,search,ih]

def poolDraw := ProbComp.drawUntil (hit r x w i j) 1 (pool (w j))

theorem active (law : Replay.randomOrder shuffle) (ready : eligible r x w i j) :
    r.find shuffle x w i =ᵈ (r.search x w i j <$> poolDraw r x w i j) := by
  simp only [find,ready.1,ready.2.1,ready.2.2,not_true_eq_false,ne_eq,↓reduceIte,
    bind_pure_comp]
  exact ((shuffle_eq shuffle law (w j)).map _).trans
    (first_hit _ _ (stop r x w i j) _)

theorem shift (ready : eligible r x w i j) :
    (pool (w j)).countP (hit r x w i j) + 1 = (localSet r x w i j).card := by
  have centreOk := (Finset.mem_filter.mp (centre r x w i j ready)).2
  rw [countP_pool,localSet]
  have e : (Finset.univ.erase (w j)).filter (fun a => hit r x w i j a = true) =
      (localSet r x w i j).erase (w j) := by
    ext a
    simp [localSet]
  rw [e,Finset.card_erase_add_one (centre r x w i j ready)]
  rfl

omit [Fintype W] in
theorem cost (l : List W) : (r.search x w i j l).2 ≤ l.length := by
  induction l with
  | nil => simp [search]
  | cons a l ih =>
    rw [search]
    split <;> simp [ih]

theorem same_mean {X : Type} {p q : Law X} (h : p =ᵈ q) (f : X → Cost) :
    mean p f = mean q f := by
  unfold mean probability
  exact tsum_congr fun a => congrArg (· * f a) (h.prEvent_eq (· = a))

theorem expected (law : Replay.randomOrder shuffle) (ready : eligible r x w i j) :
    mean (r.find shuffle x w i) (fun z => z.2) ≤
      (Fintype.card W : Cost) / (localSet r x w i j).card := by
  rw [same_mean (active r x w i j shuffle law ready),under_map]
  refine (monotone _ _ (fun l => l.length) (fun l _ => Nat.cast_le.mpr (cost r x w i j l))).trans ?_
  have h := ProbComp.lintegral_evalDist_length_drawUntil_le (hit r x w i j) 1 (pool (w j))
  rw [Nat.cast_one,one_mul] at h
  have len : (pool (w j)).length + 1 = Fintype.card W := by
    have pos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨w j⟩
    simp [pool,Finset.card_erase_of_mem]
    omega
  rw [← under_map (poolDraw r x w i j) List.length (fun x => (x : Cost))]
  rw [← shift r x w i j ready,Nat.cast_add,Nat.cast_one]
  rw [show ((pool (w j)).length : Cost) + 1 = Fintype.card W by exact_mod_cast len] at h
  unfold mean probability
  rw [MeasureTheory.lintegral_countable'] at h
  refine le_trans (le_of_eq (tsum_congr ?_)) h
  intro a
  rw [prEvent_eq_evalDist_singleton,mul_comm]
  rfl

end

end CredProofs.Theory.Oracle.First
