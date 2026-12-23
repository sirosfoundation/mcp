import CredProofs.Foundations.Independent
import CredProofs.Lemmas.Probability.Distance

/-! §IV.A,D. Each occurrence gets a fresh draw, including in overlapping layouts. -/
namespace CredProofs.Lemmas.Probability.Independent
open OracleComp OracleSpec ENNReal MeasureTheory

open Distance

variable {n : ℕ} {Y : Fin n → Type}

theorem draw_succ {n : ℕ} {Y : Fin (n+1) → Type} (p : ∀ i, Law (Y i)) :
    independent (n+1) p = (p 0 >>= fun a => Fin.cases (motive := Y) a <$>
      independent n (X := fun i => Y i.succ) (fun i => p i.succ)) := by
  simp only [independent,map_eq_bind_pure_comp,Function.comp_def]

theorem distance_independent_le_sum (p q : (i : Fin n) → ProbComp (Y i)) (ε : Fin n → ℝ≥0∞)
    (each : ∀ i, distance (p i) (q i) ≤ ε i) :
    distance (independent n p) (independent n q) ≤ ∑ i, ε i := by
  induction n with
  | zero => rw [independent,independent,distance_self]; exact zero_le
  | succ n ih =>
    rw [draw_succ,draw_succ,Fin.sum_univ_succ]
    have tail := ih (Y := fun i => Y i.succ) (fun i => p i.succ) (fun i => q i.succ)
      (fun i => ε i.succ) (fun i => each i.succ)
    exact distance_bind_le_add_of_uniform_bound _ _ _ _ (each 0) fun a =>
      (distance_map (Fin.cases (motive := Y) a) _ _).trans tail

/-- Every realized component comes from its own local computation. -/
theorem possible_coord_of_possible_independent (p : (i : Fin n) → ProbComp (Y i))
    {v} (h : v ∈ support (independent n p)) : ∀ i, v i ∈ support (p i) := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    rw [draw_succ,mem_support_bind_iff] at h
    obtain ⟨a,ha,rest⟩ := h
    rw [support_map] at rest
    obtain ⟨w,hw,rfl⟩ := rest
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i =>
      exact ih (Y := fun i => Y i.succ) (fun j => p j.succ) hw i

theorem coordinate_law (p : (i : Fin n) → ProbComp (Y i)) (i : Fin n) :
    (fun z => z i) <$> independent n p =ᵈ p i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [draw_succ,map_bind]
    cases i using Fin.cases with
    | zero =>
      simp only [Functor.map_map,Fin.cases_zero]
      exact EvalDistEq.trans (my := p 0 >>= pure)
        (EvalDistEq.bind_right _ (fun a => by
          simp only [map_eq_bind_pure_comp, Function.comp_def]
          exact EvalDistEq.bind_const _ _)) (by simp)
    | succ i =>
      simp only [Functor.map_map,Fin.cases_succ]
      exact (EvalDistEq.bind_const _ _).trans (ih (Y := fun j => Y j.succ) (fun j => p j.succ) i)

theorem prob_exists_bad_le_sum (p : (i : Fin n) → ProbComp (Y i)) (bad : ∀ i, Y i → Prop)
    (ε : Fin n → ℝ≥0∞) (each : ∀ i, Pr{let y ← p i}[bad i y] ≤ ε i) :
    Pr{let z ← independent n p}[∃ i, bad i (z i)] ≤ ∑ i, ε i := by
  refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have one := each i
  rwa [← (coordinate_law p i).prEvent_eq,prEvent_map] at one


theorem zip_cases {n : ℕ} {S Y : Fin (n+1) → Type}
    (a : S 0) (s : ∀ i : Fin n, S i.succ) (b : Y 0) (y : ∀ i : Fin n, Y i.succ) :
    (fun i => (Fin.cases (motive := S) a s i, Fin.cases (motive := Y) b y i)) =
      Fin.cases (motive := fun i => S i × Y i) (a,b) (fun i => (s i, y i)) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- §IV.A,D. Sampling all the parameters first gives the same law as
    preparing each local pair separately, including the empty product. -/
theorem params_first {S : Fin n → Type} (p : ∀ i, Law (S i)) (run : ∀ i, S i → Law (Y i)) :
    independent n (X := fun i => S i × Y i) (fun i => do
      let h ← p i
      return (h, ← run i h)) =ᵈ (do
      let h ← independent n p
      let y ← independent n fun i => run i (h i)
      return fun i => (h i, y i)) := by
  induction n with
  | zero =>
    simp only [independent,pure_bind]
    have emp : (fun i : Fin 0 => Fin.elim0 (α := S i × Y i) i) =
        (fun i => (Fin.elim0 i,Fin.elim0 i)) := funext fun i => Fin.elim0 i
    rw [emp]
  | succ n ih =>
    let a : ∀ i : Fin n, Law (S i.succ) := fun i => p i.succ
    let b : ∀ i : Fin n, S i.succ → Law (Y i.succ) := fun i => run i.succ
    have tail := ih a b
    rw [draw_succ,draw_succ]
    simp only [bind_assoc,pure_bind,bind_map_left]
    refine EvalDistEq.bind_right _ fun z => ?_
    have swap := EvalDistEq.bind_bind_swap (run 0 z) (independent n a)
      (fun u t => do
        let v ← independent n fun i => b i (t i)
        return Fin.cases (motive := fun i => S i × Y i) (z,u) (fun i => (t i,v i)))
    refine EvalDistEq.trans ?_ (swap.trans ?_)
    · refine EvalDistEq.bind_right _ fun u => ?_
      have eq := tail.map (Fin.cases (motive := fun i => S i × Y i) (z,u))
      simp only [map_bind,map_pure] at eq
      exact eq
    · refine EvalDistEq.bind_right _ fun t => ?_
      rw [draw_succ]
      simp only [Fin.cases_zero,Fin.cases_succ,bind_assoc,bind_map_left,zip_cases]
      rfl

theorem unzipped {S : Fin n → Type} (p : ∀ i, Law (S i)) (run : ∀ i, S i → Law (Y i)) :
    (do
      let h ← independent n p
      return (h, ← independent n fun i => run i (h i))) =ᵈ
      ((fun z => (fun i => (z i).1,fun i => (z i).2)) <$>
        independent n (X := fun i => S i × Y i) (fun i => do
          let h ← p i
          return (h, ← run i h))) := by
  have law := (params_first p run).symm.map (fun z => (fun i => (z i).1,fun i => (z i).2))
  simp only [map_bind,map_pure] at law
  exact law


/-- §IV.A,D. The two setups and the opening tape are independent. The
    response at a given tape is still drawn with its own setup parameter. -/
theorem staged_law {A B C D E V : Type} (p : Law A) (q : Law B) (t : Law C)
    (u : A → C → Law D) (v : B → C → Law E) (out : A → B → C → D → E → V) :
    (do
      let a ← p
      let b ← q
      let c ← t
      let d ← u a c
      let e ← v b c
      return out a b c d e) =ᵈ (do
      let c ← t
      let a ← p
      let d ← u a c
      let b ← q
      let e ← v b c
      return out a b c d e) := by
  refine EvalDistEq.trans ?_ ((EvalDistEq.bind_bind_swap p t
    (fun a c => do
      let d ← u a c
      let b ← q
      let e ← v b c
      return out a b c d e)))
  refine EvalDistEq.bind_right p fun a => ?_
  refine (EvalDistEq.bind_bind_swap q t _).trans (EvalDistEq.bind_right t fun c => ?_)
  exact EvalDistEq.bind_bind_swap q (u a c) (fun b d => do
    let e ← v b c
    return out a b c d e)

section Splitting

variable {n : ℕ} {S : Fin n → Type}

theorem replaceHead {S : Fin (n+1) → Type}
    (a x : S 0) (t : ∀ i : Fin n, S i.succ) :
    Function.update (Fin.cases (motive := S) a t) 0 x = Fin.cases (motive := S) x t := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.update_self,Fin.cases_zero]
  | succ i => rw [Function.update_of_ne (Fin.succ_ne_zero i),Fin.cases_succ,Fin.cases_succ]

theorem replaceTail {S : Fin (n+1) → Type}
    (a : S 0) (i : Fin n) (x : S i.succ) (t : ∀ j : Fin n, S j.succ) :
    Function.update (Fin.cases (motive := S) a t) i.succ x =
      Fin.cases (motive := S) a (Function.update t i x) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm,Fin.cases_zero,Fin.cases_zero]
  | succ j =>
    by_cases h : j = i
    · subst j
      rw [Function.update_self,Fin.cases_succ,Function.update_self]
    · rw [Function.update_of_ne (mt Fin.succ_inj.mp h),Fin.cases_succ,Fin.cases_succ,
        Function.update_of_ne h]

/-- Independently resample one coordinate of the product. -/
theorem resample (s : ∀ i, ProbComp (S i)) (i : Fin n) :
    (do let v ← independent n s
        (fun x => Function.update v i x) <$> s i) =ᵈ independent n s := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [draw_succ,bind_assoc]
    cases i using Fin.cases with
    | zero =>
      simp only [bind_map_left,replaceHead]
      refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
      simp only [map_eq_bind_pure_comp,Function.comp_def]
      exact EvalDistEq.bind_bind_swap _ _ _
    | succ i =>
      refine EvalDistEq.bind_right _ fun a => ?_
      have h := (ih (fun j => s j.succ) i).map (Fin.cases (motive := S) a)
      rw [map_bind] at h
      simp only [bind_map_left,replaceTail,Functor.map_map] at *
      exact h

theorem install_parameter (s : ∀ i, ProbComp (S i)) (i : Fin n) :
    (do let x ← s i
        (fun v => Function.update v i x) <$> independent n s) =ᵈ independent n s := by
  refine EvalDistEq.trans ?_ (resample s i)
  simp only [map_eq_bind_pure_comp,Function.comp_def]
  exact EvalDistEq.bind_bind_swap _ _ _

theorem map_coords {S Y : Fin n → Type} (p : ∀ i, Law (S i)) (q : ∀ i, Law (Y i))
    (f : ∀ i, S i → Y i) (h : ∀ i, (f i <$> p i) =ᵈ q i) :
    ((fun x i => f i (x i)) <$> independent n p) =ᵈ independent n q := by
  induction n with
  | zero =>
    simp only [independent,map_pure]
    have eq : (fun i : Fin 0 => f i (Fin.elim0 i)) = (fun i => Fin.elim0 i) :=
      funext fun i => Fin.elim0 i
    rw [eq]
  | succ n ih =>
    rw [draw_succ,draw_succ,map_bind]
    refine EvalDistEq.trans ?_ ((h 0).bind_left _)
    rw [bind_map_left]
    refine EvalDistEq.bind_right _ fun a => ?_
    have tail := ih (fun i => p i.succ) (fun i => q i.succ) (fun i => f i.succ)
      (fun i => h i.succ)
    have eq (z : ∀ i : Fin n, S i.succ) :
        (fun i => f i (Fin.cases (motive := S) a z i)) =
          Fin.cases (motive := Y) (f 0 a) (fun i => f i.succ (z i)) := by
      funext i
      cases i using Fin.cases <;> rfl
    have mapped := tail.map (Fin.cases (motive := Y) (f 0 a))
    simp only [Functor.map_map] at mapped ⊢
    rw [funext eq]
    exact mapped

theorem delete_coord (s : ∀ i, Law (S i)) (i : Fin n) :
    ((fun v j (_ : j ≠ i) => v j) <$> independent n s) =ᵈ
      independent n (X := fun j => j ≠ i → S j) (fun j =>
        if h : j = i then pure (fun ne => (ne h).elim)
        else (fun a _ => a) <$> s j) := by
  refine map_coords (Y := fun j => j ≠ i → S j) s _ (fun _ x _ => x) ?_
  intro j
  split
  · next e =>
      subst j
      rw [map_eq_bind_pure_comp]
      refine (EvalDistEq.bind_right _ (fun a => ?_)).trans (EvalDistEq.bind_const _ _)
      have eq : (fun _ : i ≠ i => a) = (fun ne => (ne rfl).elim) := by
        funext ne
        exact (ne rfl).elim
      simp only [Function.comp_def,eq]
      exact EvalDistEq.rfl
  · exact EvalDistEq.rfl

theorem split_coord (s : ∀ i, Law (S i)) (i : Fin n) :
    ((fun v => (v i,fun j (_ : j ≠ i) => v j)) <$> independent n s) =ᵈ (do
      let x ← s i
      let r ← independent n (X := fun j => j ≠ i → S j) (fun j =>
        if h : j = i then pure (fun ne => (ne h).elim)
        else (fun a _ => a) <$> s j)
      return (x,r)) := by
  refine ((install_parameter s i).symm.map _).trans ?_
  rw [map_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  have h := (delete_coord s i).map (Prod.mk a)
  have eq (z : ∀ i, S i) :
      (fun j (ne : j ≠ i) => Function.update z i a j) = (fun j _ => z j) := by
    funext j ne
    exact Function.update_of_ne ne _ _
  simp only [Functor.map_map,Function.update_self,eq]
  simpa only [Functor.map_map,Function.comp_def,map_eq_bind_pure_comp,bind_assoc,pure_bind] using h

end Splitting

end CredProofs.Lemmas.Probability.Independent
