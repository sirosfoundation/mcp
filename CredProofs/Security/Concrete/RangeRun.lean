import CredProofs.Security.Concrete.RangeWallet

/-! App. D.A. Read all three tagged challenges on the given prior. Rejection preserves the front and prior. Every successful issue has the exact fresh preparation rate. -/
namespace CredProofs.Security.Concrete.RangeRun
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G] {d : Nat}
open Concrete.RangeFrame
variable (s : Config G N D d)
open Concrete.RangeWallet
variable (k : Frˣ) (m : Values) (v : Frˣ) (sig : G × Fr) (n : N)
  (t : Prior G N D d)
local notation "pk" => k.val • s.U
local notation "makeR" => play s (pk) m v sig n
local notation "eqA" => Classical.typeDecidableEq (Query G N D d)
open scoped Classical in
def read (r : Tape d) : Law (Report G N D d) :=
  let p := (makeR) r 0
  if enabled (front p) then (do
    let (a,t') ← Lookup.read eqA true t (address s p)
    return (front p,some ((makeR) r a,a),t'))
  else pure (front p,none,t)

def program := draw (Tape d) >>= read s k m v sig n t

def accepts (x : Report G N D d) : Prop :=
  ∃ p w, x.2.1 = some (p,w) ∧ x.1 = front p ∧ checks s k.val n p w ∧
    ∀ i, x.2.2 (address s p i) = some (w i)

omit [AddCommGroup G] [Module Fr G] in
theorem stored (a : Fin 3 → Query G N D d) (w : Words) (t' : Prior G N D d)
    (h : possible (Lookup.read eqA true t a) (w,t')) :
    (∀ x y, t x = some y → t' x = some y) ∧ ∀ i, t' (a i) = some (w i) := by
  let o := Oracle.mk eqA word
  simp only [possible,Lookup.read,ite_true,mem_support_bind_iff,Prod.exists,
    mem_support_pure_iff,Prod.mk.injEq] at h
  obtain ⟨x,v,hx,y,z,hy,b,c,hb,rfl,rfl⟩ := h
  obtain ⟨kx,x₀⟩ := Four.step o hx
  obtain ⟨ky,y₀⟩ := Four.step o hy
  obtain ⟨kb,b₀⟩ := Four.step o hb
  refine ⟨fun i j h => kb _ _ (ky _ _ (kx i j h)),?_⟩
  intro i
  fin_cases i
  · exact kb _ _ (ky _ _ x₀)
  · exact kb _ _ y₀
  · exact b₀

theorem on_tape [DecidableEq G] (r : Tape d) (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig))
    (x : Report G N D d) (h : possible (read s k m v sig n t r) x) :
    (∀ i j, t i = some j → x.2.2 i = some j) ∧ (accepts s k n x ↔ gate s m v r) ∧
    x.1 = front ((makeR) r 0) := by
  unfold read at h
  by_cases a : gate s m v r
  · have act : enabled (front ((makeR) r 0)) := a
    simp only [ite_eq_left act,possible,mem_support_bind_iff,Prod.exists,mem_support_pure_iff] at h
    obtain ⟨w,t',h,rfl⟩ := h
    have old := stored t _ _ _ h
    refine ⟨old.1,iff_of_true ⟨_,_,rfl,rfl,correct s k m v sig n r w good ok hs a,?_⟩ a,rfl⟩
    rw [aligned s k m v sig n r w 0 good.range ok]
    exact old.2
  · have deny : ¬enabled (front ((makeR) r 0)) := a
    simp only [ite_eq_right deny,possible,mem_support_pure_iff] at h
    subst x
    exact ⟨fun _ _ h => h,iff_of_false (by simp [accepts]) a,rfl⟩

open Lemmas.Probability.Rate Lemmas.Probability.Events

def projected (r : Tape d) := (r.2.1,r.2.2.1)
def swap (q : Tape d × (Fr × Pair)) :=
  ((q.1.1,q.2.1,q.2.2,q.1.2.2.2),projected q.1)

theorem chance [DecidableEq G] (good : Good s) (ok : allowed s m)
    (hs : possible (issue s k.val (v.val • s.H,m)) (some sig)) :
    probability (program s k m v sig n t) (accepts s k n) = (1 - (scalarOrder : Cost)⁻¹)^3 := by
  have inv : Function.Involutive (swap (d:=d)) := fun _ => rfl
  have prod : projected <$> draw (Tape d) =ᵈ draw (Fr × Pair) :=
    Uniform.swap projected swap inv.injective (fun _ => rfl)
  let f (z : Fr × Pair) := (v.val + z.1) • s.H ≠ 0 ∧ ∀ j, commits s m z.2 j ≠ 0
  have prep : gate s m v <$> draw (Tape d) =ᵈ
      Schemes.Honest.prepared (draw Fr) s.H s.g s.h v (m ∘ pos) := by
    have law := (prod.trans (FieldDraws.product (draw Fr) _
      EvalDistEq.rfl (FieldDraws.vector Fr 2))).map f
    rw [← comp_map] at law
    simp only [map_bind,map_pure] at law
    exact law
  have law := prep.prEvent_eq id
  rw [prEvent_map] at law
  refine Eq.trans ?_ (law.trans (HonestRates.preparation s.H s.g s.h v (m ∘ pos)
    good.hh good.blind good.cyc))
  exact decide_at _ _ _ _ fun r _ x hx => (on_tape s k m v sig n t r good ok hs x hx).2.1
end

end CredProofs.Security.Concrete.RangeRun
