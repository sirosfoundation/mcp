import CredProofs.Schemes.Supply
import CredProofs.Schemes.Keyed
import CredProofs.Schemes.Roster
import CredProofs.Lemmas.Probability.Shuffled

/-! §VII. The fresh-exponent signer has two distinct excluded values. Keyed registration uses one public readiness bit. -/
namespace CredProofs.Security.Issuer.Refusal
open OracleComp ENNReal Schemes Primitives

open MeasureTheory
variable {F : Type} [Field F] [Fintype F]

theorem excluded (draw : Law F) (x : F) (u : uniform draw) (key : x ≠ 0) :
    probability draw (fun e => e = 0 ∨ x + e = 0) = 2 / (Fintype.card F : Cost) := by
  have eq : (fun e => x + e = 0) = (fun e => e = -x) := by
    funext e
    simp [add_comm x,eq_neg_iff_add_eq_zero]
  have sep : ∀ a : F, a = 0 → ¬ x + a = 0 := by
    rintro a rfl
    simpa
  have split : probability draw (fun e => e = 0 ∨ x + e = 0) =
      probability draw (· = 0) + probability draw (fun e => x + e = 0) := by
    let : MeasurableSpace F := ⊤
    simp only [probability,prEvent_eq_evalDist_of_discrete]
    have dis : Disjoint {a : F | a = 0} {a | x + a = 0} :=
      Set.disjoint_left.mpr (fun {a} => sep a)
    exact measure_union dis (by trivial)
  rw [split,eq,u,u,div_eq_mul_inv,two_mul]

theorem bbs :
  ∀ {F G : Type} [Field F] [Fintype F] [DecidableEq F] [Zero G] [DecidableEq G]
    [SMul F G] (draw : Law F) (B : (Fin 6 → F) → G) (x : F) (m : Fin 6 → F),
    uniform draw → x ≠ 0 → B m ≠ 0 →
    probability (BBS.draw draw B x m) (· = none) = 2 / Fintype.card F := by
  intro F G _ _ _ _ _ _ draw B x m u key good
  have ev : (fun e => BBS.response B x e m = none) = (fun e => e = 0 ∨ x + e = 0) := by
    funext e
    by_cases zero : e = 0 <;> simp [BBS.response,key,good,zero]
  simp only [BBS.draw,probability,prEvent_map,ev]
  exact excluded draw x u key

theorem keyed :
  ∀ {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
    [DecidableEq G] [Module F G] (draw : Law F) (B : G) (Y : Fin 6 → G)
    (x : F) (P : G) (m : Fin 6 → F),
    uniform draw → x ≠ 0 → P ≠ 0 → Keyed.numerator B Y P m ≠ 0 →
    probability (Keyed.issue draw B Y x P m) (· = none) = (Fintype.card F : Cost)⁻¹ := by
  intro F G _ _ _ _ _ _ draw B Y x P m u _ _ good
  unfold Keyed.issue
  have em (e : F) : x + e = 0 ↔ e = -x := by rw [add_comm,← eq_neg_iff_add_eq_zero]
  rw [← u (-x)]
  unfold probability
  rw [prEvent_bind_eq_tsum,prEvent_eq_tsum_ite]
  refine tsum_congr fun e => ?_
  by_cases eq : e = -x <;> simp [good,em,eq]

theorem cache :
  ∀ {n : Nat} {H Sig : Type} (a : Roster.Account n H Sig) (credit : Nat) (h : H),
    a.key = some h → a.cached = none →
    let xs := (List.finRange n).filterMap fun i => (a.live i).map (fun r => (i,r))
    (credit < xs.length → Roster.drain a credit = (none,a,credit,[])) ∧
    (xs.length ≤ credit →
      let z := Roster.drain a credit
      z.1 = some (h,xs.reverse) ∧ z.2.2 = (credit-xs.length,xs.map Prod.fst) ∧
      Roster.drain z.2.1 z.2.2.1 = (z.1,z.2.1,z.2.2.1,[])) := by
  intro n H Sig a credit h hk hc
  dsimp only
  constructor
  · intro short
    simp only [Roster.drain,hk,hc,gt_iff_lt,short,ite_true]
  · intro enough
    simp only [Roster.drain,hk,hc,gt_iff_lt,not_lt.mpr enough,ite_false,true_and]

theorem registered :
  ∀ {F G : Type} [Field F] [Fintype F] [DecidableEq F] [AddCommGroup G]
    [DecidableEq G] [Module F G] (d : Law F) (units : Law Fˣ)
    (H B : G) (Y : Fin 6 → G) (x : F) (m : Fin 6 → F) (z : (G × (Fin 6 → F)) × F),
    uniform d → x ≠ 0 → H ≠ 0 →
    possible (Keyed.enroll units H m) z →
      z.1 = (z.2 • H,m) ∧ z.1.1 ≠ 0 ∧
      (Keyed.numerator B Y z.1.1 m ≠ 0 →
        sameLaw (Option.isSome <$> Keyed.issue d B Y x z.1.1 m) (Keyed.readyCoin d)) := by
  intro F G _ _ _ _ _ _ d units H B Y x m z u hx Hnz hz
  simp only [possible,Keyed.enroll,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,rfl⟩ := hz
  have nz := smul_ne_zero h.ne_zero Hnz
  refine ⟨rfl,nz,fun good => ?_⟩
  apply Lemmas.Probability.Shuffled.evalDistEq_of_forall_eq
  have bad := keyed d B Y x _ m u hx nz good
  intro b
  simp only [prEvent_map,Keyed.readyCoin]
  cases b
  · simpa only [Option.isSome_eq_false_iff,Option.isNone_iff_eq_none,decide_eq_false_iff_not,not_not,probability] using
      bad.trans (u 0).symm
  · simp only [decide_eq_true_eq,ne_eq,← Option.ne_none_iff_isSome]
    rw [prEvent_not_eq_one_sub,prEvent_not_eq_one_sub]
    exact congrArg (fun r : Cost => 1-r) (bad.trans (u 0).symm)

end CredProofs.Security.Issuer.Refusal
