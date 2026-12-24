import CredProofs.Security.Concrete.Slots

/-! §VII. All partners are taken from the retained run. The same assembly supplies the evidence and the two reduction outputs. -/
namespace CredProofs.Security.Concrete.Sibling
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Honest Concrete.Scalars
noncomputable section
variable {A I R S T N P E : Type} {q m : Nat} {o : Oracle A Word}
open Concrete.Slots
variable (f : Slots.Protocol A I R N P E m)
  (d : Slots.Client A I S T N P q) (pre : Law (Phase A Word I S R)) (nonce : Law N)
  (o : Oracle A Word)
local notation "g" => (game f d pre nonce o)

theorem picked (z : Replay.Trial g) (i : Fin m)
    (pair : succeeds (Replay.partner g z.1.1 z.1.2 i) (z.2 i).1) :
    ∃ p, peers f d pre nonce o z.1.2 z.2 i = some p ∧
      beside f z.1.1.1.issuer z.1.2.1 i p := by
  obtain ⟨t,run,h₁,h₂,key,_,u,v,old,new,fresh⟩ := pair
  obtain ⟨u',hu',accept⟩ := h₁.2
  obtain ⟨v',hv',accept'⟩ := h₂.2
  have uu := Option.some.inj (hu'.symm.trans old)
  have vv := Option.some.inj (hv'.symm.trans new)
  subst u'
  subst v'
  refine ⟨t.1,?_,key,u,v,accept,accept',fresh⟩
  change z.1.2.2.2 (f.key z.1.2.1 i) = some u at old
  change t.2.2 (f.key t.1 i) = some v at new
  simp [peers,old,run,new,nextPacket]
  rfl

theorem resolve (iss loc : I → List R → P → E → Prop)
    (check : ∀ k n p, f.mandatory k n p → ∀ (ps : Fin m → P),
      (∀ i, beside f k p i (ps i)) → ∀ log,
      (∃ r ∈ log, f.explains k r p (f.extract p ps)) ∨
      iss k log p (f.extract p ps) ∨ loc k log p (f.extract p ps))
    (sh : Word → Law (List Word)) :
    Replay.resolves g (reader f d pre nonce o iss loc) sh := by
  intro z _ accept partners
  choose ps eq hp using fun i => picked f d pre nonce o z i (partners i)
  have read : compute f d pre nonce o z.1.2 z.2 = some (f.extract z.1.2.1 ps) := by
    unfold compute
    rw [funext eq]
    exact Slots.all _ _ _
  rcases check _ _ _ accept.1 ps hp z.1.1.1.entitled with original|external|conflict
  · exact .inl ⟨_,read,original⟩
  · exact .inr (.inl ⟨_,read,external⟩)
  · exact .inr (.inr ⟨_,read,conflict⟩)

end

end CredProofs.Security.Concrete.Sibling
