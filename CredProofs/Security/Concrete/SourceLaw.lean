import CredProofs.Security.Concrete.BbsMissing

/-! App. E.B. Simulate the full empty-table BBS report with its public readiness coin and the auxiliary pair. The signing exponent and old authentication are absent from this rule. -/
namespace CredProofs.Security.Concrete.SourceLaw
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.Triad Concrete.ThreeMarked Concrete.BbsPort Concrete.BbsReply
open Concrete.Kept Concrete.HeldView Model
open Lemmas.Probability.Rate Lemmas.Probability.Events
variable (s : Config G H T N D) (pm : Bool)

open Concrete.BbsEmpty Concrete.BbsMissing Lemmas.Probability
variable (k : Frˣ) (m : Vector6) (n : N)
local notation "pk₀" => k.val • s.bp
local notation "nym₀" => Pseudonym.nym s.z s.scope m
def flag : Law Bool := (fun e : Fr => decide (e ≠ 0 ∧ e ≠ -1)) <$> draw Fr

def publicView (pk : H) (pair : G × G) (d : Fr) (y : G) (n : N) : Law (View G H N D) :=
  do
    if ← flag then sample s pm pk pair d y n
    else pure (refusal empty)

theorem signed (sig : G × Fr) (pair : G × G)
    (link : Visible.linked k.val pair)
    (nz : num s (pk₀) m ≠ 0) (auth : (k.val + sig.2) • sig.1 = num s (pk₀) m)
    (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) (date : (m 1).val ≤ 40176) :
    BbsEmpty.whole s pm (pk₀) m n (some sig) =ᵈ sample s pm (pk₀) pair (m 0) (nym₀) n := by
  apply EvalDistEq.bind_right
  intro w
  have he := (BbsTape.law s k pair m sig n w link nz auth cyc date).map
    (fun z => emit s pm (pk₀) n w z.packet)
  rw [← comp_map,← comp_map,map_eq_bind_pure_comp,map_eq_bind_pure_comp] at he
  refine he.trans ?_
  apply EvalDistEq.bind_right
  intro v
  simp only [Function.comp_apply,hide_nym s pm (pk₀) pair (m 0) (nym₀) n w v]
  exact EvalDistEq.rfl

variable [DecidableEq G]
theorem privacy (pair : G × G) (link : Visible.linked k.val pair)
    (nz : num s (pk₀) m ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (date : (m 1).val ≤ 40176) :
    issued s pm k m n =ᵈ publicView s pm (pk₀) pair (m 0) (nym₀) n := by
  let V := sample s pm (pk₀) pair (m 0) (nym₀) n
  let branch (b : Bool) := if b then V else pure (refusal empty)
  let Y := BBS.draw (draw Fr) (num s (pk₀)) k.val m
  have congr : issued s pm k m n =ᵈ Y >>= fun z => branch z.isSome := by
    apply EvalDistEq.bind_congr_of_support
    rintro (_|sig) hs
    · exact EvalDistEq.rfl
    · exact signed s pm k m n sig pair link nz (Honest.BBSPoints.issued _ _ _ _ _ hs) cyc date
  have eq : Option.isSome <$> Y =ᵈ flag := by
    have hz : probability (Option.isSome <$> Y) (· = false) = probability flag (· = false) := by
      have ha := Issuer.Refusal.bbs (draw Fr) (num s (pk₀)) _ m (atoms Fr) k.ne_zero nz
      have hb := Issuer.Refusal.excluded (draw Fr) 1 (atoms Fr) one_ne_zero
      refine Eq.trans ?_ ((ha.trans hb.symm).trans ?_)
      · rw [probability,prEvent_map]
        apply congrArg (probability Y)
        funext a
        cases a <;> simp
      · rw [flag,probability,probability,prEvent_map]
        apply congrArg (probability (draw Fr))
        funext a
        by_cases zero : a = 0 <;> simp [zero,add_comm,eq_neg_iff_add_eq_zero]
    apply Shuffled.evalDistEq_of_forall_eq
    rintro (_|_)
    · exact hz
    · have h : (fun b : Bool => b = true) = (fun b => ¬ b = false) := by
        funext b; cases b <;> simp
      rw [h,prEvent_not_eq_one_sub,prEvent_not_eq_one_sub]
      exact congrArg (fun v : Cost => 1-v) hz
  have he := eq.bind_left branch
  rw [bind_map_left] at he
  exact congr.trans he
end

end CredProofs.Security.Concrete.SourceLaw
