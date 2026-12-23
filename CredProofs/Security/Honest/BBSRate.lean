import CredProofs.Security.Honest.BBSPoints
import CredProofs.Security.Honest.Responses
import CredProofs.Security.Honest.Book
import CredProofs.Security.Issuer.Refusal

/-! App. C. Charge BBS signing, opening, word, response and pseudonym guards in the actual attempt. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.BBSRate
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest Lemmas.Probability.Rate
theorem bbs_rate :
  ∀ {F G H T N D : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [DecidableEq G] [Module F G] [AddCommGroup H] [Module F H]
    [AddCommGroup T] [Module F T] {pm : Bool}
    (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)
    (e : G → H → T) (bp : H) (key : Fˣ) (P Q : G) (Y : Fin 6 → G) (dom : F),
    1 < Fintype.card F → CharP F (Fintype.card F) → Fintype.card F ≤ 2^192 * 2^192 → u.eligible m →
    uniform d.field → uniform d.units → bp ≠ 0 → bilinear (F := F) e →
    Relations.messageBase P Q Y dom (encode F m) ≠ 0 →
    let run := Honest.bbs u d m e bp key P Q Y dom
    let failure := probability run (fun z => ¬ success m z)
    failure ≤ (18 + 3*(pm.toNat : Cost)) / Fintype.card F ∧
    (Fintype.card F = scalarOrder →
      failure ≤ ((2 : Cost)^250)⁻¹ ∧ ∃ z, possible run z ∧ success m z) := by
  intro F G H T N D _ _ _ _ _ _ _ _ _ _ pm u d m e bp key P Q Y dom _ ch fits ok uf _ _ lin nz
  let v := encode F m
  let M := Relations.messageBase P Q Y dom
  let s := 1 - (Fintype.card F : Cost)⁻¹
  let vals := fun k => v (offset pm k).succ
  let cond := fun ρ : Fin (width pm) → F => ∀ k, vals k • u.g + ρ k • u.h ≠ 0
  let pay := probability word (fun w => decode (F:=F) w ≠ 0) * (s^(8+width pm)*s^pm.toNat)
  let run := bbs u d m e bp key P Q Y dom
  have result : probability run (success m) =
      (1-2/(Fintype.card F : Cost)) * (s^(width pm)*pay) := by
    unfold run bbs
    refine (Trial.single _ _ _ _ (s^width pm * pay) ?_).trans ?_
    · intro sig hs n
      have issued := BBSPoints.issued d.field M key v sig hs
      refine (contingent _ _ _ cond pay ?_).trans ?_
      · intro ρ _
        apply toss
        intro i _
        apply toss
        intro j _
        obtain ⟨na,nb,nt,valid,check⟩ := BBSPoints.verify e bp key M v sig i j lin nz issued
        let useWord := fun w : Word =>
          (decode (F:=F) w) • (sig.2,-i.val,-j.val⁻¹,(fun k : Fin 5 => v k.succ),ρ)
        refine Responses.order d.field _ uf useWord (cond ρ) (s^pm.toNat) ?_
        intro a b c r₁ r₂ w
        rw [show s^pm.toNat = _ from (Predicates.predicates u d m ok uf n ρ).symm]
        apply Trial.transform
        intro y
        refine ⟨fun h => ⟨⟨h.1.2.2.2.1,h.1.2.2.2.2.1,h.1.2.2.2.2.2.1⟩,h.1.2.2.2.2.2.2,h.2.2.1⟩,?_⟩
        rintro ⟨⟨hc,hw,ans⟩,hy,hv⟩
        exact ⟨⟨na,nb,nt,hc,hw,ans,hy⟩,valid,hv,
          BBSPoints.address u.g u.h P Q Y dom v (offset pm) sig i j ρ (a,b,c,r₁,r₂) (decode w),
          rfl,hw,na,nb,nt,hc,ans.1,ans.2.1,ans.2.2.1,ans.2.2.2.1,ans.2.2.2.2,check⟩
      · exact congrArg (· * pay)
          (Prepared.commitments d.field u.g u.h vals uf ok.2.2.1 ok.2.2.2.1)
    · rw [Trial.not_refused,Issuer.Refusal.bbs _ _ _ _ uf key.ne_zero nz]
  have bound : probability run (fun z => ¬ success m z) ≤
      (18+3*(pm.toNat : Cost)) / Fintype.card F := by
    rw [show probability run (fun z => ¬ success m z) = 1 - probability run (success m)
          from prEvent_not_eq_one_sub _ _,result]
    exact Book.bound (F:=F) pm fits
  refine ⟨bound,fun card => ?_⟩
  rw [card] at bound
  have small := bound.trans (Guards.numerical pm)
  exact ⟨small,Guards.available _ _ small⟩

end CredProofs.Security.Honest.BBSRate
