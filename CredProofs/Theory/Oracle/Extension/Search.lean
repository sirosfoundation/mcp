import CredProofs.Theory.Oracle.Partners
import CredProofs.Theory.Oracle.Extension.Run

/-! Local replay follows the first occurrence, including earlier prover queries and repetitions. -/
namespace CredProofs.ReplayExtension
open OracleComp ENNReal Primitives Model
open scoped Classical
noncomputable section

variable {A W I R S T N P Q E F : Type} {q m : Nat}

variable (f : Protocol A W I R N P E (m+1)) (g : Protocol A W I R N Q F m) (π : P → Q)
  (d : Program A W I S T N P q) (pre : Law (Phase A W I S R)) (nonce : Law N)
  (o : Oracle A W)
local notation "big" => (game f d pre nonce o)
local notation "small" => (game g (project π d) pre nonce o)

variable (h : Retains f g π)
include h

theorem checked (x : (big).Context) {y : (big).Run} {z : (small).Run}
    (l : related f g π d pre nonce o y z) (i : Fin m) :
    (small).checked x z i ↔ (big).checked x y i.castSucc := by
  change g.session z.1 = x.2.1 ∧ succeeds (g.check x.1.issuer z.1 i) (z.2.2 (g.key z.1 i)) ↔
    f.session y.1 = x.2.1 ∧ succeeds (f.check x.1.issuer y.1 i.castSucc) (y.2.2 (f.key y.1 i.castSucc))
  erw [l.2.2,l.1,h.nonce,funext (h.test x.1.issuer y.1 i)]

theorem accepts (x : (big).Context) {y : (big).Run} {z : (small).Run}
    (l : related f g π d pre nonce o y z) (ok : (big).accepts x y) :
    (small).accepts x z := by
  refine ⟨?_,fun i => (checked f g π d pre nonce o h x l i).mpr (ok.2 i.castSucc)⟩
  change g.mandatory x.1.issuer x.2.1 z.1
  erw [l.1]
  exact h.start _ _ _ ok.1

theorem positions (x : (big).Context) (w : (big).Words) (i : Fin m) :
    ∃ j : Fin (q+m), (small).location ((small).run x (cut w)) i = some j ∧
      (big).location ((big).run x w) i.castSucc = some j.castSucc := by
  let z := (small).run x (cut w)
  let y := (big).run x w
  have l : related f g π d pre nonce o y z := run f g π d pre nonce o h x w
  cases loc : (small).location z i with
  | none =>
    erw [Replay.location,List.find?_eq_none] at loc
    exact False.elim (loc _ (List.mem_finRange (Fin.natAdd q i))
      (decide_eq_true (Theory.Oracle.Tape.verify_position (small) x (cut w) i)))
  | some j =>
    refine ⟨j,rfl,?_⟩
    have fst := Theory.Oracle.Position.location_first (small) i j z loc
    have key : g.key z.1 i = f.key y.1 i.castSucc := by erw [l.1,h.key]
    change z.2.1 j = some (g.key z.1 i) ∧ ∀ t, t < j → z.2.1 t ≠ some (g.key z.1 i) at fst
    erw [key,l.2.1] at fst
    erw [Replay.location,← List.ofFn_id,List.find?_ofFn_eq_some]
    refine ⟨decide_eq_true fst.1,j.castSucc,rfl,?_⟩
    intro k hk hk'
    let t : Fin (q+m) := ⟨k.val,lt_trans (show k.val < j.val from hk) j.isLt⟩
    exact fst.2 t hk (of_decide_eq_true hk')

theorem matchAt (x : (big).Context) (w : (big).Words) (i : Fin m) (j : Fin (q+m)) :
    ((small).location ((small).run x (cut w)) i = some j ∧
       (small).checked x ((small).run x (cut w)) i) ↔
    ((big).location ((big).run x w) i.castSucc = some j.castSucc ∧
       (big).checked x ((big).run x w) i.castSucc) := by
  obtain ⟨k,l,r⟩ := positions f g π d pre nonce o h x w i
  erw [l,r,checked f g π d pre nonce o h x (run f g π d pre nonce o h x w)]
  exact and_congr (show some k = some j ↔ some k.castSucc = some j.castSucc by simp) Iff.rfl

omit h in
def result {m : Nat} {U V : Type} (p : Protocol A W I R N U V m) (q : Nat)
    (i : Fin m) (c : U × (Fin (q+m) → Option A) × Table A W)
    (a : Option (U × (Fin (q+m) → Option A) × Table A W) × Nat) : Option U := do
  let _ ← c.2.2 (p.key c.1 i)
  let t ← a.1
  let _ ← t.2.2 (p.key t.1 i)
  return t.1

omit h in
theorem samePart {y v : (big).Run} {z u : (small).Run}
    (l : related f g π d pre nonce o y z) (r : related f g π d pre nonce o v u)
    (i : Fin m) (n : Nat) :
    (result f q i.castSucc y (some v,n)).map π = result g q i z (some u,n) := by
  unfold result
  erw [l.2.2]
  cases y.2.2 (f.key y.1 i.castSucc)
  · rfl
  change (do let _ ← v.2.2 (f.key v.1 i.castSucc); some v.1).map π =
    (do let _ ← u.2.2 (g.key u.1 i); some u.1)
  erw [r.2.2,r.1]
  cases v.2.2 (f.key v.1 i.castSucc) <;> rfl

omit h in
theorem empty {m : Nat} {U V : Type} (p : Protocol A W I R N U V m) (q : Nat)
    (i : Fin m) (c : U × (Fin (q+m) → Option A) × Table A W) (n : Nat) :
    result p q i c (none,n) = none := by
  unfold result
  cases c.2.2 (p.key c.1 i) <;> rfl

theorem searches (x : (big).Context) (w : (big).Words) (i : Fin m)
    (j : Fin (q+m)) (l : List W) :
    let a := (big).search x w i.castSucc j.castSucc l
    let b := (small).search x (cut w) i j l
    (result f q i.castSucc ((big).run x w) a).map π =
      result g q i ((small).run x (cut w)) b ∧ a.2 = b.2 := by
  induction l with
  | nil =>
    dsimp only
    erw [Replay.search,Replay.search,empty,empty]
    exact ⟨rfl,rfl⟩
  | cons v l ih =>
    dsimp only at ih ⊢
    erw [Replay.search,Replay.search,← update w j v]
    have eq := matchAt f g π d pre nonce o h x (Function.update w j.castSucc v) i j
    by_cases ok : (big).location ((big).run x (Function.update w j.castSucc v)) i.castSucc = some j.castSucc ∧
        (big).checked x ((big).run x (Function.update w j.castSucc v)) i.castSucc
    · erw [ite_eq_left ok,ite_eq_left (eq.mpr ok)]
      by_cases good : f.compatible i.castSucc (w j.castSucc) v
      · have hb : (big).compatible i.castSucc (w j.castSucc) v := good
        have hs : (small).compatible i (cut w j) v := (h.ok _ _ _).mp good
        erw [ite_eq_left hb,ite_eq_left hs]
        exact ⟨samePart f g π d pre nonce o (run f g π d pre nonce o h x w)
          (run f g π d pre nonce o h x _) i 1,rfl⟩
      · have hb : ¬ (big).compatible i.castSucc (w j.castSucc) v := good
        have hs : ¬ (small).compatible i (cut w j) v := mt (h.ok _ _ _).mpr good
        erw [ite_eq_right hb,ite_eq_right hs,empty,empty]
        exact ⟨rfl,rfl⟩
    · erw [ite_eq_right ok,ite_eq_right (mt eq.mp ok)]
      exact ⟨ih.1, congrArg (· + 1) ih.2⟩

theorem countedReplies (sh : W → Law (List W)) (x : (big).Context) (w : (big).Words)
    (ok : (big).accepts x ((big).run x w)) (i : Fin m) :
    ((fun a => ((result f q i.castSucc ((big).run x w) a).map π,a.2)) <$>
      (big).find sh x w i.castSucc) =
    ((fun a => (result g q i ((small).run x (cut w)) a,a.2)) <$> (small).find sh x (cut w) i) := by
  obtain ⟨j,l,r⟩ := positions f g π d pre nonce o h x w i
  have rel := run f g π d pre nonce o h x w
  have a := accepts f g π d pre nonce o h x rel ok
  have key : (small).address ((small).run x (cut w)).1 i =
      (big).address ((big).run x w).1 i.castSucc := by
    change g.key _ i = f.key _ i.castSucc
    erw [rel.1,h.key]
  unfold Replay.find
  dsimp only
  erw [ite_eq_right (not_not.mpr ok),ite_eq_right (not_not.mpr a),key]
  by_cases prior : x.1.table ((big).address ((big).run x w).1 i.castSucc) ≠ none
  · erw [ite_eq_left prior,ite_eq_left prior,map_pure,map_pure,empty,empty]
    rfl
  · erw [ite_eq_right prior,ite_eq_right prior,l,r]
    dsimp only
    erw [map_bind,map_bind]
    apply OracleComp.bind_congr_of_forall_mem_support
    intro xs _
    erw [map_pure,map_pure]
    have pair := searches f g π d pre nonce o h x w i j xs
    exact congrArg pure (Prod.ext pair.1 pair.2)

end
end CredProofs.ReplayExtension
