import CredProofs.Security.Concrete.FullFirst

/-! App. E.C. The actual first three responses have identical laws on shared priors and admit a public reconstruction on fresh addresses. -/
namespace CredProofs.Security.Concrete.FirstLaw
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.FullFrame
variable (k : Frˣ) (m : Vector6) (secret : Fr) (sig : G × Fr) (n : N)
  (t : Cache G N D)
local notation "pk₀" => k.val • s.U
local notation "nym₀" => Pseudonym.nym s.z s.scope m

open Concrete.FullFirst Concrete.SharpSample
variable [DecidableEq G]
local notation "make₃" => response s k m secret sig n
local notation "active₃" => Ready s k m secret sig

theorem fixed (w : Triple) (ok : active₃) :
    (fun v => make₃ v w) <$> draw SharpReply.Tape =ᵈ
      (fun v => publicResponse s pk₀ (m 0) nym₀ n v w) <$> draw SharpReply.Tape := by
  have auth := (Security.Honest.KeyedRate.issued _ _ _ _ _ _ _ ok.signed).2
  have h := (SharpTape.public_law s m secret sig n (decode ∘ extend w 0) k
    ok.gen ok.cyc auth ok.nz ok.ok.2.1).map head3
  rw [← comp_map,← comp_map] at h
  exact h

omit [DecidableEq G] in
theorem rolled (ok : Owners.usable s.scope s.base s.z m) :
    program s k m secret sig n t =ᵈ (do
      let w ← Kept.words
      let v ← draw SharpReply.Tape
      pure (output s t w (resolved s k m secret sig n t v w))) := by
  refine (EvalDistEq.bind_right _ (fun v => actual s k m secret sig n t v ok)).trans ?_
  exact EvalDistEq.bind_bind_swap _ _ (fun v w => pure (output s t w
    (resolved s k m secret sig n t v w)))

theorem two (u : Vector6) (other : Fr) (tag : G × Fr)
    (ok : active₃) (ok' : Ready s k u other tag)
    (d : m 0 = u 0) (ny : nym₀ = Pseudonym.nym s.z s.scope u) :
    program s k m secret sig n t =ᵈ program s k u other tag n t := by
  refine (rolled s k m secret sig n t ok.ok).trans (EvalDistEq.trans ?_
    (rolled s k u other tag n t ok'.ok).symm)
  apply EvalDistEq.bind_right
  intro w
  have h := ChosenAnswers.selected (draw SharpReply.Tape) (draw SharpReply.Tape)
    (make₃) (response s k u other tag n) (route s t w) 0
    (fun v i j => congrArg (fun a => Lookup.lookup true t a w) (aligned s k m secret sig n v i j ok.ok))
    (fun v i j => congrArg (fun a => Lookup.lookup true t a w) (aligned s k u other tag n v i j ok'.ok))
    (fun a => by
      have ha := fixed s k m secret sig n a ok
      rw [d,ny] at ha
      exact ha.trans (fixed s k u other tag n a ok').symm)
  have he := h.map (output s t w)
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at he
  exact he

def Clear :=
  ∀ v, allowed (make₃ v 0).front → ∀ i, t (addr3 s (make₃ v 0) i) = none

omit [DecidableEq G] in
theorem miss (clear : Clear s k m secret sig n t) (v : SharpReply.Tape) (w : Triple)
    (pre : allowed (make₃ v 0).front) :
    route s t w (make₃ v 0) = w := by
  simp only [route,Lookup.lookup,Lookup.coin,clear v pre,Option.getD_none,ite_true]
  funext i; fin_cases i <;> rfl

theorem fresh (ok : active₃) (clear : Clear s k m secret sig n t) :
    program s k m secret sig n t =ᵈ simulator s pk₀ (m 0) nym₀ n t := by
  refine (rolled s k m secret sig n t ok.ok).trans ?_
  apply EvalDistEq.bind_right
  intro w
  have eq := (fixed s k m secret sig n w ok).map (fun p => record s t p w)
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at eq
  refine EvalDistEq.trans ?_ eq
  apply EvalDistEq.bind_right
  intro v
  rw [output,lookup s k m secret sig n t v w ok.ok]
  by_cases pre : allowed (make₃ v 0).front
  · rw [resolved,miss s k m secret sig n t clear v w pre]
    exact EvalDistEq.rfl
  · have no : ¬allowed (make₃ v w).front := pre
    have deny : ¬allowed (resolved s k m secret sig n t v w).front := pre
    simp only [Function.comp_apply,FullFirst.record,ite_eq_right no,ite_eq_right deny]
    exact EvalDistEq.rfl
end

end CredProofs.Security.Concrete.FirstLaw
