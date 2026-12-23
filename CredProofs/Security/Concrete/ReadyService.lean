import CredProofs.Security.Concrete.HolderService
import CredProofs.Security.Concrete.Readiness

/-! App. D.E. The public readiness bit has the actual supported registration law. The delayed signing bound is for the same full request. -/
namespace CredProofs.Security.Concrete.ReadyService
open OracleComp ENNReal Schemes Primitives

open Model Concrete.Scalars Concrete.Registration Concrete.Owners
noncomputable section
variable {A W N T : Type} {G : Type} [AddCommGroup G] [DecidableEq G] [Module Fr G]
  (o : Oracle A W) (U H B : G) (Y : Fin 6 → G) (g b : G)
  (z : Fr) (scope base : G) (k : Frˣ)
  (showAt : (G × Vector6) → Fr → (G × Fr) → N → Table A W → Law (T × Table A W))
open Concrete.HolderService
theorem keyed (n : Nat) (mock : (G × Vector6) → N → Table A W → Law (T × Table A W)) :
    let s := live o U H B Y g b z scope base k showAt n
    let reg := sharp U H B Y g b
    s.splitting ⟨fun _ => reg.ready,mock⟩ (1 / scalarOrder) := by
  intro s reg q ok
  have good := (allowed_iff B Y z scope base q).mp ok
  have law := Readiness.keyedReady U H B Y g b k q good.1 good.2.1
  obtain ⟨d,h,cost⟩ := law
  have issued : s.issue q = reg.sign k q := ite_eq_left ok
  change ∃ d : Law (G × Fr), sameLaw (s.issue q) (Lemmas.Probability.Split.mixture reg.ready d) ∧
    distance (some <$> d) (s.issue q) ≤ 1 / scalarOrder
  rw [issued,one_div]
  exact ⟨d,h,cost⟩

theorem point (m : Vector6) (q : G × Vector6) (v : Fr) (hh : H ≠ 0)
    (openSlot : possible (Keyed.enroll (draw Frˣ) H m) (q,v))
    (ok : allowed B Y z scope base q = true) :
    let reg := sharp U H B Y g b
    q = (v • H,m) ∧ q.1 ≠ 0 ∧ v ≠ 0 ∧
    sameLaw (Option.isSome <$> reg.sign k q) reg.ready := by
  have good := (allowed_iff B Y z scope base q).mp ok
  have link := Issuer.Refusal.registered (draw Fr) (draw Frˣ) H B Y k.val m (q,v)
    (atoms _) k.ne_zero hh openSlot
  have he : q = (v • H,m) := link.1
  subst q
  exact ⟨rfl,good.1,fun e => good.1 (by rw [e]; exact zero_smul _ _),link.2.2 good.2.1⟩

end

end CredProofs.Security.Concrete.ReadyService
