import CredProofs.Security.Concrete.BbsPrice

/-! App. E.B. Charge the real exponent refusal, both commitments, the ten responses, the challenge and any PM stop, once. -/
namespace CredProofs.Security.Concrete.BbsMissing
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

open Concrete.BbsPrice
variable [DecidableEq G] (k : Frˣ) (m : Vector6) (n : N)
local notation "pk₀" => k.val • s.bp
def issued :=
  BBS.draw (draw Fr) (num s (pk₀)) k.val m >>= BbsEmpty.whole s pm (pk₀) m n

omit [DecidableEq G] in
theorem displayed (pk : H) (sig : G × Fr)
    (ns : s.scope ≠ 0) (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y) :
    probability (BbsEmpty.whole s pm pk m n (some sig)) (fun v => cut pm v ≠ none) =
      probability words feeLive * (a₀^2 * (a₀^10 * a₀^pm.toNat)) := by
  unfold BbsEmpty.whole
  apply contingent
  intro w _
  by_cases hw : feeLive w
  · rw [fee_true hw,one_mul]
    exact price s pm pk m sig n w ns hh cyc hw
  · rw [fee_false hw,zero_mul]
    apply prEvent_eq_zero_of_forall_mem_support
    intro z hz h
    simp only [mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨v,_,rfl⟩ := hz
    exact hw ((available s pm _ _ _ _).mp h).2.1

theorem delivery (ns : s.scope ≠ 0) (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (nz : num s (pk₀) m ≠ 0) :
    probability (issued s pm k m n) (fun v => cut pm v ≠ none) =
      (1-2/(Fintype.card Fr : Cost)) * (a₀^2 *
        (probability word (fun w => decode (F:=Fr) w ≠ 0) * (a₀^10 * a₀^pm.toNat))) := by
  have K : probability words feeLive = probability word (fun w => decode (F:=Fr) w ≠ 0) := by
    apply decide_at
    intro w _ u hu
    simp only [possible,mem_support_bind_iff,mem_support_pure_iff] at hu
    obtain ⟨_,_,_,_,rfl⟩ := hu
    rfl
  refine (contingent _ _ _ (· ≠ none)
    (probability words feeLive * (a₀^2 * (a₀^10 * a₀^pm.toNat))) ?_).trans ?_
  · rintro (_|sig) _
    · simp [BbsEmpty.whole,probability,fee,cut,refusal]
    · rw [fee_true (by simp),one_mul]
      exact displayed s pm m n _ sig ns hh cyc
  · rw [Honest.Trial.not_refused,Issuer.Refusal.bbs _ _ _ _ (atoms Fr) k.ne_zero nz,K,
      mul_left_comm (probability word _)]

theorem missing (ns : s.scope ≠ 0) (hh : s.h ≠ 0) (cyc : ∀ y : G, ∃ d : Fr, d • s.h = y)
    (nz : num s (pk₀) m ≠ 0) :
    probability (issued s pm k m n) (fun v => cut pm v = none) ≤ ((2 : Cost)^250)⁻¹ := by
  let : CharP Fr (Fintype.card Fr) := HonestRates.characteristic
  have h := Honest.Book.bound (F:=Fr) false HonestRates.fitsWord
  let a := (1-2/(Fintype.card Fr : Cost)) * (a₀^2 *
        (probability word (fun w => decode (F:=Fr) w ≠ 0) * (a₀^10 * a₀^false.toNat)))
  have ha : a ≤ 1 := (delivery s false k m n ns hh cyc nz).symm.le.trans (prEvent_le_one _)
  have he : probability (issued s pm k m n) (fun v => cut pm v ≠ none) = a * a₀^pm.toNat := by
    rw [delivery s pm k m n ns hh cyc nz]
    simp only [a,Bool.toNat_false,pow_zero,mul_one,mul_assoc]
  have z := (prEvent_not_eq_one_sub (issued s pm k m n) (fun v => cut pm v ≠ none))
  simp only [not_not] at z
  refine le_trans (le_of_eq z) ?_
  rw [show Pr{let v ← issued s pm k m n}[cut pm v ≠ none] = _ from he]
  refine (Honest.Book.product _ _ ha (pow_le_one' tsub_le_self _)).trans ?_
  refine (add_le_add h (Honest.Book.power _ pm.toNat)).trans ?_
  rw [order,← div_eq_mul_inv]
  refine le_trans ?_ (Honest.Guards.numerical pm)
  rw [← ENNReal.add_div]
  cases pm <;> norm_num
  gcongr
  norm_num

end

end CredProofs.Security.Concrete.BbsMissing
