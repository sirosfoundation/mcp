import CredProofs.Security.Concrete.HonestRow
import CredProofs.Security.Concrete.Owners
import CredProofs.Security.Issuer.Refusal

/-! App. C.B–C. A common vector before nonce selection. The nonce law and digest callback may be instantiated independently at each core. -/
namespace CredProofs.Security.Concrete.Three
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.HonestRow Concrete.HonestRates
open Schemes.Honest
noncomputable section
variable {G H T : Type} [AddCommGroup G] [DecidableEq G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T]

theorem common (pm : Bool) (g h scope base : G) (z : Fr)
    (ng : g ≠ 0) (nh : h ≠ 0) (nz : scope ≠ 0) (nb : base ≠ 0)
    (cyclic : ∀ y : G, ∃ a : Fr, a • h = y)
    (e : G → H → T) (bp : H) (hp : bp ≠ 0) (lin : bilinear (F := Fr) e)
    (P Q : G) (Y : Fin 6 → G) (hy : Y 0 ≠ 0) (domain : H → Fr) (sk : Frˣ)
    (U V B : G) (Z : Fin 6 → G) (ne : U ≠ V) (nu : U ≠ 0) (nv : V ≠ 0) :
    ∃ (m : Fin 6 → Nat) (v : Frˣ),
      (if pm then separateInput m else rangeInput m) ∧
      (∀ key : PSKeys, probability ((Registration.ps g bp e).sign key (encode Fr m)) (· = none) = 0) ∧
      probability ((Registration.bbs bp e P Q Y domain).sign sk (encode Fr m)) (· = none) = 2 / scalarOrder ∧
      (∀ key : Frˣ, probability ((sharp U V B Z g h).sign key (v.val • V,encode Fr m))
        (· = none) = (scalarOrder : Cost)⁻¹) ∧
      ∀ (N D : Type) (nonce : Law N) (hash : N → Fr → (Fin (width pm) → G) → D),
        let u := request pm g h scope base z hash
        let d := coins nonce
        u.eligible m ∧
        (∀ key : PSKeys,
          let run := Schemes.Honest.ps u d m e g bp key
          probability run (success m) = (1 - (scalarOrder : Cost)⁻¹)^pm.toNat ∧
          ∃ y, possible run y ∧ success m y) ∧
        (let run := Schemes.Honest.bbs u d m e bp sk P Q Y (domain (sk.val • bp))
         probability run (fun y => ¬ success m y) ≤ ((2 : Cost)^250)⁻¹ ∧
         ∃ y, possible run y ∧ success m y) ∧
        (∀ key : Frˣ,
          let run := keyed u d m U V B Z key v
          probability run (success m) = (1 - (scalarOrder : Cost)⁻¹)^(if pm then 6 else 4 : Nat) ∧
          ∃ y, possible run y ∧ success m y) := by
  obtain ⟨a,ok⟩ := suitable pm g h scope base z ng nh nz nb cyclic
  obtain ⟨d,num⟩ := HonestRow.numerator pm P Q Y (domain (sk.val • bp)) a hy
  let m := fields pm a d
  obtain ⟨v,hv,_⟩ := Owners.shared V B Z nv (encode Fr m) (encode Fr m)
  refine ⟨m,v,?_,?_,?_,?_,?_⟩
  · have valid := (ok d Unit Unit (fun _ _ _ => ())).1
    split at valid <;> rename_i hpm <;> simp only [hpm,↓reduceIte] <;> exact valid.1
  · intro key
    change probability (some <$> PS.issue (draw Frˣ) g (key.1.val,fun i => (key.2 i).val) (encode Fr m)) (· = none) = 0
    simp [probability]
  · have value := Issuer.Refusal.bbs (draw Fr) _ _ _ (atoms Fr) sk.ne_zero num
    rw [order] at value
    exact value
  · intro key
    have value := Issuer.Refusal.keyed (draw Fr) B Z key.val _ _
      (atoms Fr) key.ne_zero (smul_ne_zero v.ne_zero nv) hv
    rw [order] at value
    exact value
  · intro N D nonce hash
    let u := request pm g h scope base z hash
    have admitted := ok d N D hash
    refine ⟨admitted,fun key => publicPS u nonce m e bp g key admitted ng hp lin,
      publicBBS u nonce m e bp sk P Q Y domain admitted hp lin num,fun key => ?_⟩
    have count : keyedRate scalarOrder (width pm) pm =
        (1 - (scalarOrder : Cost)⁻¹)^(if pm then 6 else 4 : Nat) := by cases pm <;> rfl
    rw [← count]
    exact privateKey u nonce m U V B Z key v admitted ne nu nv hv

end

end CredProofs.Security.Concrete.Three
