import CredProofs.Security.Honest.Trial
import CredProofs.Security.Honest.Pairing

/-! App. C. Exact PS acceptance for the complete signed attempt. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.PSRate
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest Lemmas.Probability.Rate
theorem ps_rate :
  ∀ {F G H T N D : Type} [Field F] [Fintype F] [DecidableEq F]
    [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
    [AddCommGroup T] [Module F T] {pm : Bool}
    (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)
    (e : G → H → T) (base : G) (bp : H) (key : Fˣ × (Fin 6 → Fˣ)),
    1 < Fintype.card F → u.eligible m → uniform d.field → uniform d.units →
    base ≠ 0 → bp ≠ 0 → bilinear (F := F) e →
    let run := Honest.ps u d m e base bp key
    probability run (success m) = (1 - (Fintype.card F : Cost)⁻¹)^pm.toNat ∧
    ∃ z, possible run z ∧ success m z := by
  intro F G H T N D _ _ _ _ _ _ _ _ _ pm u d m e base bp key big ok uf _ nz _ lin
  let v := encode F m
  let sk := (key.1.val,fun i => (key.2 i).val)
  let price := (1 - (Fintype.card F : Cost)⁻¹)^pm.toNat
  have result : probability (ps u d m e base bp key) (success m) = price := by
    unfold ps
    refine (Trial.single _ _ _ _ price ?_).trans ?_
    · intro sig hs n
      rw [possible,support_map] at hs
      obtain ⟨sg,hs,eq⟩ := hs
      cases eq
      simp only [PS.issue,mem_support_bind_iff,mem_support_pure_iff] at hs
      obtain ⟨coin,_,rfl⟩ := hs
      have valid := Pairing.signed e bp sk v coin base nz lin
      apply toss
      intro ρ _
      apply toss
      intro z _
      apply toss
      intro r _
      apply toss
      intro a _
      apply toss
      intro b _
      apply toss
      intro c _
      apply toss
      intro w _
      obtain ⟨ne,addr⟩ := Pairing.randomized e bp sk v u.g u.h
        (fun i => (offset pm i).succ) _ r z ρ (a,b,c) (decode w) lin valid rfl
      refine Eq.trans ?_ (Predicates.predicates u d m ok uf n ρ)
      apply decide_at
      intro y _ target h
      rw [eq_of_mem_support_pure _ h]
      exact ⟨fun f => ⟨f.1.2,f.2.2.1⟩,fun f => ⟨⟨ne,f.1⟩,valid,f.2,⟨ne,rfl⟩,addr⟩⟩
    · simp [probability]
  exact ⟨result,live _ _ (result.trans_ne (Guards.positive big pm.toNat))⟩

end CredProofs.Security.Honest.PSRate
