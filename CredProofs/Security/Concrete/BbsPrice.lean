import CredProofs.Security.Concrete.BbsEmpty
import CredProofs.Security.Concrete.FieldDraws

/-! App. E.B. Exact delivery probability at a nonzero decoded challenge. No independence of overlapping predicate witnesses is required. -/
namespace CredProofs.Security.Concrete.BbsPrice
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Concrete.NativeRead Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]
open Concrete.Triad Concrete.ThreeMarked Concrete.BbsPort Concrete.BbsReply
open Concrete.Kept Concrete.HeldView Model
open Lemmas.Probability.Rate Lemmas.Probability.Events
variable (s : Config G H T N D) (pm : Bool)
open Concrete.BbsEmpty
local notation "a₀" => (1 - (Fintype.card Fr : Cost)⁻¹)

def feeLive (w : Words) := decode (F:=Fr) (w 0) ≠ 0

theorem mask (ns : s.scope ≠ 0) :
    probability (draw Tape) (fun u => Kept.guard pm (ready s.toSetup u)) = a₀^pm.toNat := by
  cases pm with
  | false => simp [Kept.guard,probability]
  | true =>
    have h := FieldDraws.tail.prEvent_eq (fun u =>
      (Pseudonym.image s.g s.h s.scope s.z u).2 ≠ 0)
    rw [prEvent_map] at h
    simpa only [Kept.guard,ready,forall_const,Bool.toNat_true,pow_one] using!
      h.trans (Honest.Mask.mask _ _ _ _ _ (atoms Fr) ns)

theorem independent :
    draw BbsReply.Coins =ᵈ (do
      let ρ ← Schemes.Honest.vector (draw Fr) 2
      let u ← draw (Frˣ × Frˣ)
      let a ← Honest.Responses.masks (draw Fr) 2
      let t ← draw Tape
      pure (ρ,u,a,t)) := by
  have p := FieldDraws.product _ _ FieldDraws.responses (show draw Tape =ᵈ _ from EvalDistEq.rfl)
  have q := FieldDraws.product _ _ (show draw (Frˣ × Frˣ) =ᵈ _ from EvalDistEq.rfl) p
  have r := FieldDraws.product _ _ (FieldDraws.vector Fr 2) q
  simp only [bind_assoc,pure_bind] at r
  exact r

theorem price (pk : H) (m : Vector6) (sig : G × Fr) (n : N) (w : Words)
    (ns : s.scope ≠ 0) (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (good : feeLive w) :
    probability (do let v ← draw BbsReply.Coins; pure (presented s pm pk m sig n w v))
      (fun z => cut pm z ≠ none) = a₀^2 * (a₀^10 * a₀^pm.toNat) := by
  let allowed (ρ : Opening) := ∀ j, commits s.toSetup m ρ j ≠ 0
  have he := EvalDistEq.bind_left independent
    (fun v => (pure (presented s pm pk m sig n w v) : Law _))
  simp only [bind_assoc,pure_bind] at he
  unfold probability
  rw [he.prEvent_eq]
  refine (contingent _ _ _ allowed (a₀^10 * a₀^pm.toNat) ?_).trans ?_
  · intro ρ _
    apply toss
    intro u _
    let x := decode (F:=Fr) (w 0) • (sig.2,-u.1.val,-u.2.val⁻¹,(fun k : Fin 5 => m k.succ),ρ)
    by_cases h : allowed ρ
    · rw [fee_true h,one_mul]
      refine (contingent _ _ _ (fun y => nonzero (y+x)) (a₀^pm.toNat) ?_).trans ?_
      · intro y _
        rw [← mask s pm ns]
        by_cases hy : nonzero (y+x)
        · rw [fee_true hy,one_mul]
          apply decide_at
          intro t _ z hz
          rw [eq_of_mem_support_pure _ hz,presented,available]
          exact and_iff_right h |>.trans ((and_iff_right good).trans ((and_iff_right hy).trans
            (imp_congr_right fun _ => FamilyTape.gate s.toSetup m ρ _ _ t)))
        · rw [fee_false hy,zero_mul]
          apply prEvent_eq_zero_of_forall_mem_support
          intro z hz hb
          rw [mem_support_bind_iff] at hz
          obtain ⟨t,_,hz⟩ := hz
          rw [eq_of_mem_support_pure _ hz,presented,available] at hb
          exact hy hb.2.2.1
      · exact congrArg (fun z : Cost => z * a₀^pm.toNat) (Honest.Responses.accepted (draw Fr) (atoms Fr) x)
    · rw [fee_false h,zero_mul]
      apply prEvent_eq_zero_of_forall_mem_support
      intro z hz hb
      simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
      obtain ⟨y,_,t,_,rfl⟩ := hz
      exact h ((available s pm _ _ _ _).mp hb).1
  · have eq : probability (Schemes.Honest.vector (draw Fr) 2) allowed = a₀^2 := by
      unfold allowed commits Relations.commitments
      exact Honest.Prepared.commitments (draw Fr) s.g s.h
        (fun i => m (overlap.positions i)) (atoms Fr) hh cyc
    rw [eq]

end

end CredProofs.Security.Concrete.BbsPrice
