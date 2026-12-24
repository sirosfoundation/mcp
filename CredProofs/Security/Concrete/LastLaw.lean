import CredProofs.Security.Concrete.FullLast

/-! App. E.C. The same polynomial responses for any valid openings on a common table, and exact public simulation on fresh PM addresses. -/
namespace CredProofs.Security.Concrete.LastLaw
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (t : Last G N D) (f : Header3 G N D) (y : G)
local notation "o₄" => pmOracle G N D
local notation "D₄" => f.commitments ∘ overlap.coefficients

open Concrete.FullLast
variable (v : Mask)

theorem fixed (w : Word) :
    (fun a => reply v a w) <$> draw Mask =ᵈ
      (fun a => ((decode w,a) : PM)) <$> draw Mask := by
  have eq := (Uniform.permute (fun a : Mask => a + decode (F:=Fr) w • v)
    (fun _ _ h => add_right_cancel h)).map (fun a => (decode (F:=Fr) w,a))
  rw [← comp_map] at eq
  exact eq

theorem rolled (ok : FullLast.valid s f y v) :
    program s t f y v =ᵈ (do
      let w ← word
      let a ← draw Mask
      pure (output s t f y w (resolved s t f y v a w))) := by
  refine (EvalDistEq.bind_right _ (fun a => actual s t f y v a ok)).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ (fun a w => pure (output s t f y w
    (resolved s t f y v a w)))

theorem independent (a : Mask) (w u z : Word) (ok : FullLast.valid s f y v) :
    route s t f y w (reply v a u) = route s t f y w (reply v a z) := by
  simp only [route,aligned s f y v a _ ok]

theorem two (u : Mask) (ok : FullLast.valid s f y v) (ok' : FullLast.valid s f y u) :
    program s t f y v =ᵈ program s t f y u := by
  refine (rolled s t f y v ok).trans (EvalDistEq.trans ?_ (rolled s t f y u ok').symm)
  apply EvalDistEq.bind_right
  intro w
  have h := ChosenAnswers.selected (draw Mask) (draw Mask) (reply v) (reply u)
    (route s t f y w) 0 (fun a i j => independent s t f y v a w i j ok)
    (fun a i j => independent s t f y u a w i j ok')
    (fun a => (fixed v a).trans (fixed u a).symm)
  have he := h.map (output s t f y w)
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at he
  simp only [route,aligned s f y v _ _ ok,aligned s f y u _ _ ok'] at he
  exact he

def Clear :=
  ∀ (f : Header3 G N D) (first : (Fin 2 → G) × G),
    t (f.context,f.digest,f.nonce,f.commitments ∘ overlap.coefficients,y,first) = none

theorem fresh (ok : FullLast.valid s f y v) (clear : Clear t y) :
    program s t f y v =ᵈ simulator s t f y := by
  refine (rolled s t f y v ok).trans ?_
  apply EvalDistEq.bind_right
  intro w
  have eq := (fixed v w).map (fun p => record s t f y p w)
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at eq
  refine EvalDistEq.trans ?_ eq
  apply EvalDistEq.bind_right
  intro a
  have miss (p : PM) : t (addr4 s f y p) = none := clear f _
  simp only [output,resolved,route,Lookup.coin,tag,miss,Option.getD_none,Function.comp_apply]
  exact EvalDistEq.rfl
end

end CredProofs.Security.Concrete.LastLaw
