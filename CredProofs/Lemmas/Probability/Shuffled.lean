import CredProofs.Lemmas.Probability.Sampling
import CredProofs.Lemmas.Probability.Expectation

/-! §V.B. The full draw is uniform on the permutations of the pool. Identify a shuffle solely by its law. -/
namespace CredProofs.Lemmas.Probability.Shuffled
open OracleComp OracleSpec ENNReal MeasureTheory

theorem evalDistEq_of_forall_eq {α : Type} (mx my : ProbComp α)
    (h : ∀ x, Pr{let y ← mx}[y = x] = Pr{let y ← my}[y = x]) : mx =ᵈ my :=
  EvalDistEq.of_forall_prEvent_eq fun p => by
    classical
    have h1 := prEvent_eq_tsum_ite mx p
    have h2 := prEvent_eq_tsum_ite my p
    simp only [h] at h1
    exact h1.trans h2.symm

open Expectation
variable {W : Type}

theorem unique (p q : Law W) (supp : ∀ a, possible p a ↔ possible q a)
    (pu : ∀ a b, possible p a → possible p b → probability p (· = a) = probability p (· = b))
    (qu : ∀ a b, possible q a → possible q b → probability q (· = a) = probability q (· = b)) :
    p =ᵈ q := by
  refine evalDistEq_of_forall_eq p q fun x => ?_
  have empty (t : Law W) (a : W) (ha : ¬ possible t a) : probability t (· = a) = 0 := by
    exact prEvent_eq_zero_of_forall_mem_support t _ (fun b hb eq => ha (eq ▸ hb))
  change probability p _ = probability q _
  by_cases hx : possible p x
  · rw [← constant q (probability p _),← constant p (probability q _)]
    unfold mean
    refine tsum_congr fun y => ?_
    by_cases hy : possible p y
    · rw [pu x y hx hy,qu x y ((supp x).mp hx) ((supp y).mp hy),mul_comm]
    · rw [empty p y hy,empty q y (mt (supp y).mpr hy),zero_mul,zero_mul]
  · rw [empty p x hx,empty q x (mt (supp x).mpr hx)]

noncomputable def deck (l : List W) := ProbComp.drawUntil (fun _ => true) l.length l

theorem self (l : List W) : possible (deck l) l := by
  induction l with
  | nil => simp [possible,deck]
  | cons x l ih =>
    rw [possible,deck,List.length_cons,ProbComp.mem_support_drawUntil_cons_iff]
    exact ⟨0,rfl,by simpa [deck,possible] using ih⟩

theorem perm {l d : List W} (hl : l.Nodup) : possible (deck l) d ↔ d.Perm l := by
  constructor
  · intro hd
    have nd := ProbComp.nodup_of_mem_support_drawUntil (fun _ => true) l.length l.length l rfl hl d hd
    have sub := ProbComp.mem_of_mem_support_drawUntil (fun _ => true) l.length l.length l rfl d hd
    have len := ProbComp.countP_of_mem_support_drawUntil (fun _ => true) l.length l.length l rfl d hd
    simp at len
    classical
    have e : d.toFinset = l.toFinset :=
      Finset.eq_of_subset_of_card_le (fun _ h => List.mem_toFinset.mpr (sub _ (List.mem_toFinset.mp h)))
        (by rw [List.toFinset_card_of_nodup nd,List.toFinset_card_of_nodup hl,len])
    exact (List.perm_ext_iff_of_nodup nd hl).mpr fun a => by
      simpa using (show a ∈ d.toFinset ↔ a ∈ l.toFinset by rw [e])
  · intro hp
    have e := ProbComp.support_drawUntil_congr (fun _ => true) l.length l.length l d rfl
      hp.length_eq hl (hp.nodup_iff.mpr hl) fun _ => hp.mem_iff.symm
    rw [possible,deck,e,← hp.length_eq]
    exact self d

theorem uniform [Countable W] {l : List W} (hl : l.Nodup) (x y : List W)
    (hx : possible (deck l) x) (hy : possible (deck l) y) :
    probability (deck l) (· = x) = probability (deck l) (· = y) := by
  let : MeasurableSpace (List W) := ⊤
  have one (u : List W) (h : possible (deck l) u) :
      probability (deck l) (· = u) =
        ((l.length.descFactorial l.length : Nat) : Cost)⁻¹ := by
    unfold probability
    rw [prEvent_eq_evalDist_of_discrete]
    have e := ProbComp.evalDist_drawUntil_apply (fun _ => true) l.length l.length l rfl hl u h
    rw [((perm hl).mp h).length_eq] at e
    exact e
  exact (one x hx).trans (one y hy).symm

theorem first_hit {Z : Type} (f : List W → Z) (g : W → Bool)
    (stop : ∀ pre x tail, g x = true → f (pre ++ x :: tail) = f (pre ++ [x]))
    (l : List W) : (f <$> deck l) =ᵈ (f <$> ProbComp.drawUntil g 1 l) := by
  induction hn : l.length generalizing l f with
  | zero =>
    have e := List.length_eq_zero_iff.mp hn
    subst l
    simp [deck]
  | succ n ih =>
    cases l with
    | nil => simp at hn
    | cons x xs =>
      simp only [List.length_cons,Nat.succ.injEq] at hn
      simp only [deck,List.length_cons,ProbComp.drawUntil_cons,map_bind]
      apply EvalDistEq.bind_right
      intro i
      let a := (x :: xs)[i.val]'(by simpa using i.isLt)
      let tail := (x :: xs).eraseIdx i.val
      have len : tail.length = n := by
        simp [tail,List.length_eraseIdx_of_lt (by simpa using i.isLt : i.val < (x :: xs).length),hn]
      simp only [Functor.map_map,↓reduceIte]
      by_cases good : g a = true
      · have flat : (fun t => f (a :: t)) = fun _ => f [a] :=
          funext (fun z => stop [] a z good)
        rw [flat]
        simp only [map_eq_bind_pure_comp,Function.comp_def]
        exact (EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_const _ _).symm
      · change ((f ∘ (a :: ·)) <$> ProbComp.drawUntil _ xs.length tail) =ᵈ
          ((f ∘ (a :: ·)) <$> ProbComp.drawUntil g (if g a then 0 else 1) tail)
        rw [ite_eq_right good,show xs.length = tail.length from hn.trans len.symm]
        exact ih (f ∘ (a :: ·)) (fun pre y t h => stop (a :: pre) y t h) tail len

end CredProofs.Lemmas.Probability.Shuffled
