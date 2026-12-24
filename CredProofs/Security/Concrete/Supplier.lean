import CredProofs.Security.Concrete.Registration
import CredProofs.Security.Issuer.Supply

/-! §VII.B and App. D.E. The private auxiliary issuance uses the public domain of this very registration. Its vector is separate from the entitled log. -/
namespace CredProofs.Security.Concrete.Supplier
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration
noncomputable section

variable {G H D : Type} [AddCommGroup G] [DecidableEq G] [Module Fr G]
  [AddCommGroup H] [Module Fr H]
  (h : H) (pair : G → H → D) (P Q : G) (Y : Fin 6 → G) (domain : H → Fr)

theorem supplied (hy : Y 0 ≠ 0) (k : Frˣ) :
    (bbs h pair P Q Y domain).supplied k scalarOrder
      (fun m => id (id m) = m ∧ admits m = true) := by
  let B := Relations.messageBase P Q Y (domain (Relations.bbsKey h k))
  let a := BBS.supply (draw Fr) B k.val
  have ha : a.eligible scalarOrder := by
    rw [← order]
    exact Issuer.Supply.eligible _ _ _ _ _ _ (atoms Fr) k.ne_zero hy
  refine ⟨ha,fun m hm => ⟨rfl,rfl,(admission m).mpr (ha.1 m hm).1⟩,?_⟩
  intro out
  cases out with
  | inl signed =>
    exact (prEvent_mono a.vector _ (fun m => m = signed.1)
      (fun m same => (Option.some.inj same).symm)).trans (ha.2.2 signed.1)
  | inr alternative =>
    change probability a.vector (fun w => none = some w) ≤ _
    simp [probability]

theorem auxiliary (hy : Y 0 ≠ 0) (k : Frˣ) :
    let reg := bbs h pair P Q Y domain
    reg.publish k = (k : Fr) • h ∧
    probability (reg.auxiliary k) (· = none) ≤ 2 / scalarOrder ∧
    ∀ z, possible (reg.auxiliary k) z →
      z = none ∨ ∃ m pair, z = some (some m,pair) ∧ admits m = true ∧
        Relations.messageBase P Q Y (domain (reg.publish k)) m ≠ 0 ∧
        Visible.linked (k : Fr) pair := by
  let pk := fun x : Fr => x • h
  obtain ⟨d,hd,good,miss,valid⟩ := Issuer.Supply.supplier
    (draw Fr) P Q Y pk (fun t => some (domain t)) (k : Fr)
    (atoms _) k.ne_zero hy (fun _ _ => rfl)
  have he : domain (pk k.val) = d := Option.some.inj hd
  subst d
  let a := BBS.supply (draw Fr)
    (Relations.messageBase P Q Y (domain (pk k.val))) k.val
  let run := a.report (fun pair => pure pair)
  let score := fun z : Option (G × G) × List Vector6 =>
    z.1.map (fun pair => (z.2.head?.map id,pair))
  have law : (bbs h pair P Q Y domain).auxiliary k = score <$> run := rfl
  dsimp only
  refine ⟨rfl,?_,?_⟩
  · rw [law,probability,prEvent_map,← order]
    exact (prEvent_mono run _ (fun z => z.1 = none)
      (by rintro ⟨o,l⟩; cases o <;> simp [score])).trans miss
  · intro z hz
    rw [possible,law,support_map] at hz
    obtain ⟨raw,hraw,rfl⟩ := hz
    rcases valid raw hraw with no | ⟨a,m,eq,hm,admitted,link⟩
    · subst raw
      exact .inl rfl
    · subst raw
      exact .inr ⟨m,a,rfl,(admission m).mpr admitted,(good.1 m hm).2,link⟩

end

end CredProofs.Security.Concrete.Supplier
