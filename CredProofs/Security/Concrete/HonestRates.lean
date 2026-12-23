import CredProofs.Security.Concrete.Registration
import CredProofs.Security.Honest.PSRate
import CredProofs.Security.Honest.BBSRate
import CredProofs.Security.Honest.KeyedRate

/-! App. C.B–C. Exact BLS order and provisioned key laws in the three one-attempt experiments. -/
namespace CredProofs.Security.Concrete.HonestRates
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Schemes.Honest
noncomputable section
variable {G H T N D : Type} [AddCommGroup G] [Module Fr G]
  [AddCommGroup H] [Module Fr H] [AddCommGroup T] [Module Fr T] {pm : Bool}

theorem size : 1 < Fintype.card Fr := lt_trans (by decide : 1 < 3) field_order

theorem characteristic : CharP Fr (Fintype.card Fr) := by
  rw [order]
  exact ZMod.charP scalarOrder

theorem fitsWord : Fintype.card Fr ≤ 2^192 * 2^192 := by
  rw [order]
  decide

def coins (w : Law N) : Coins Fr N := ⟨draw Fr,draw Frˣ,w⟩

theorem preparation {n : Nat} (holderBase g h : G) (v : Frˣ) (m : Fin n → Fr)
    (hn : holderBase ≠ 0) (nz : h ≠ 0) (cyclic : ∀ y : G, ∃ a : Fr, a • h = y) :
    probability (prepared (draw Fr) holderBase g h v m) id =
      (1 - (scalarOrder : Cost)⁻¹)^(n+1) := by
  simpa only [order] using
    Honest.Prepared.prepared_rate (draw Fr) holderBase g h v m size (atoms Fr) hn nz cyclic

variable (u : Request Fr G N D pm) (w : Law N) (m : Fin 6 → Nat)
  (e : G → H → T) (bp : H)
theorem publicPS (base : G) (sk : PSKeys) (valid : u.eligible m)
    (hb : base ≠ 0) (hp : bp ≠ 0) (lin : bilinear (F := Fr) e) :
    let run := Schemes.Honest.ps u (coins w) m e base bp sk
    probability run (success m) = (1 - (scalarOrder : Cost)⁻¹)^pm.toNat ∧
    ∃ z, possible run z ∧ success m z := by
  simpa only [order] using Honest.PSRate.ps_rate u (coins w) m e base bp sk size
    valid (atoms Fr) (atoms Frˣ) hb hp lin

variable [DecidableEq G]
theorem publicBBS (sk : Frˣ) (P Q : G) (Y : Fin 6 → G) (domain : H → Fr)
    (valid : u.eligible m) (hp : bp ≠ 0) (lin : bilinear (F := Fr) e)
    (num : Relations.messageBase P Q Y (domain (sk.val • bp)) (encode Fr m) ≠ 0) :
    let run := Schemes.Honest.bbs u (coins w) m e bp sk P Q Y (domain (sk.val • bp))
    probability run (fun z => ¬ success m z) ≤ ((2 : Cost)^250)⁻¹ ∧
    ∃ z, possible run z ∧ success m z :=
  (Honest.BBSRate.bbs_rate u (coins w) m e bp sk P Q Y (domain (sk.val • bp)) size
    characteristic fitsWord valid (atoms Fr) (atoms Frˣ) hp lin num).2 order

theorem privateKey (I H B : G) (Y : Fin 6 → G) (x v : Frˣ)
    (valid : u.eligible m) (ne : I ≠ H) (hi : I ≠ 0) (hh : H ≠ 0)
    (num : Keyed.numerator B Y (v.val • H) (encode Fr m) ≠ 0) :
    let run := keyed u (coins w) m I H B Y x v
    probability run (success m) = keyedRate scalarOrder (width pm) pm ∧
    ∃ z, possible run z ∧ success m z := by
  simpa only [order] using Honest.KeyedRate.sharp_rate u (coins w) m I H B Y x v
    size valid (atoms Fr) (atoms Frˣ) ne hi hh num

end

end CredProofs.Security.Concrete.HonestRates
