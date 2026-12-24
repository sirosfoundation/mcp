import CredProofs.Security.Concrete.ThreeNotice

/-! §VII. Observe the actual release and verification, or keep the written prefix and stop. No secret is needed after forming the marked transcript. -/
namespace CredProofs.Security.Concrete.ThreeMarked
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G K N D B F Sig X : Type} [AddCommGroup G] [Module Fr G]
open Concrete.Triad Concrete.NativeRead Concrete.Wiring Model
variable (s : Inputs K N D G B F Sig X)
open Concrete.PublicServiceData Concrete.ThreeReads
variable (pk : K) (n : N) (t : Cache K N D G F)
local notation "o" => oracle K N D G F
open Concrete.ThreeNotice Concrete.ThreeFresh

structure Ticket (K N D G B : Type) where
  packet : Packet K N D G B
  early : Prop
  late : Prop

def ticket (v : Plan K N D G B) (w : Words) : Ticket K N D G B :=
  ⟨v.play (decode ∘ w), v.before,v.afterTwo (w 0) (w 1)⟩

open scoped Classical in
def resume (w : Words) (d : Ticket K N D G B) : Outcome K N D G B F :=
  let a := address s d.packet
  if d.early ∧ t (a 0) = none ∧ t (a 1) = none then
    if d.late ∧ t (a 2) = none then
      ((some (d.packet,w),some true),triple o t a w)
    else ((none,none),pair o t a w)
  else ((none,none),t)

variable (v : Plan K N D G B)
theorem matches_trial (ht : Oracle.consistent t) (hv : Valid s pk n v)
    (clear : ∀ i, t (queries s v i) = none) :
    real s pk n t v =ᵈ (do let w ← words o; pure (resume s t w (ticket v w))) := by
  rw [verified s pk n t v ht hv]
  have fresh := ThreeFresh.fresh o t _ v.before v.afterTwo (Triad.injective s (v.play 0)) clear
  refine (fresh.bind_left (fun z => pure (outcome v z))).trans ?_
  rw [bind_assoc]
  apply EvalDistEq.bind_right
  intro w
  have ok : ∀ i, t (address s (ticket v w).packet i) = none := by
    change ∀ i, t (address s (v.play (decode ∘ w)) i) = none
    rw [hv.1 w]
    exact clear
  simp only [pure_bind,resume]
  by_cases pre : v.before
  · rw [ite_eq_left ⟨pre,ok 0,ok 1⟩]
    by_cases go : v.afterTwo (w 0) (w 1)
    · rw [ite_eq_left ⟨go,ok 2⟩]
      simp only [record,ite_eq_left pre,ite_eq_left go,ticket,hv.1 w]
      exact EvalDistEq.rfl
    · rw [ite_eq_right (fun x => go x.1)]
      simp only [record,ite_eq_left pre,ite_eq_right go,ticket,hv.1 w]
      exact EvalDistEq.rfl
  · rw [ite_eq_right (fun x => pre x.1)]
    simp only [record,ite_eq_right pre]
    exact EvalDistEq.rfl

variable {T : Type} (src : Law T)
    (play : T → Plan K N D G B) (build : Words → T → Ticket K N D G B)
def simulate : Law (Outcome K N D G B F) := do
  let w ← words o
  let z ← src
  return resume s t w (build w z)

def compare : Law (Outcome K N D G B F) := do
  let z ← src
  let w ← words o
  return resume s t w (ticket (play z) w)

theorem simulated (same : ∀ w, (fun z => ticket (play z) w) <$> src =ᵈ build w <$> src) :
    compare s t src play =ᵈ simulate s t src build := by
  refine (EvalDistEq.bind_bind_swap src (words o)
    (fun z w => pure (resume s t w (ticket (play z) w)))).trans ?_
  refine EvalDistEq.bind_right _ fun w => ?_
  have eq := (same w).map (resume s t w)
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at eq
  exact eq
end

end CredProofs.Security.Concrete.ThreeMarked
