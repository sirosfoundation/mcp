import CredProofs.Theory.Oracle.Extension.Transfer

/-! The structural law needs no entropy or disjointness assumption.
The additional partner and execution estimates use the extended layout. -/
namespace CredProofs.ReplayExtension
open OracleComp ENNReal Primitives Model
open scoped Classical
noncomputable section
variable {A W I R S T N P Q E F : Type} {q m : Nat}

open Lemmas.Probability.Bind
variable (f : Protocol A W I R N P E (m+1)) (g : Protocol A W I R N Q F m) (π : P → Q)
  (d : Program A W I S T N P q) (pre : Law (Phase A W I S R)) (nonce : Law N)
  (o : Oracle A W)
local notation "big" => (game f d pre nonce o)
local notation "small" => (game g (project π d) pre nonce o)


variable [Fintype W] [enum : Fintype N]
  (b : Replay.Budget) (sh : W → Law (List W))

def price (q m : ℕ) (b : Replay.Budget) (nonces words : ℕ) : Cost :=
  ((b.Q*b.anticipated : ℕ) : Cost) / nonces +
  ((b.multiplicity * (q+(m+1)) : ℕ) : Cost) * ((b.width : Cost) / words)

theorem resources (layout : @Replay.layout _ _ _ (big) inferInstance enum b)
    (order : Replay.randomOrder sh) :
    mean ((big).trials sh) (big).executions ≤
        1 + ((b.multiplicity * (q+(m+1)) : ℕ) : Cost) ∧
    probability ((big).trials sh) (lost f d pre nonce o) ≤
        price q m b (Fintype.card N) (Fintype.card W) := by
  have faith : (big).faithful := by
    apply Theory.Oracle.Tape.reply_tape
    intro z hz
    obtain ⟨xs,_,hit⟩ := (layout.2.2.2.1 z hz).1
    exact xs.finite_toSet.subset (fun a h => hit a h)
  refine ⟨@Theory.Oracle.Partners.effort _ _ _ (big) inferInstance enum _ sh layout faith order,?_⟩
  have sub : probability ((big).trials sh) (lost f d pre nonce o) ≤
      probability ((big).trials sh) (fun z =>
        Theory.Oracle.Original.contact (big) z ∨ Theory.Oracle.Original.absent (big) z) := by
    apply prob_mono
    rintro z _ ⟨h,no⟩
    by_cases prior : z.1.1.1.table (f.key z.1.2.1 (Fin.last m)) = none
    · exact Or.inr ⟨Fin.last m,h,prior,no⟩
    · exact Or.inl ⟨_,Option.isSome_iff_ne_none.mpr prior,_,Fin.last m,rfl,(h.2 (Fin.last m)).1⟩
  have old := @Theory.Oracle.Original.nonce _ _ _ (big) sh inferInstance enum _ layout
  have fresh := @Theory.Oracle.Partners.partners _ _ _ (big) inferInstance enum _ sh layout faith order
  exact sub.trans ((prEvent_or_le _ _ _).trans (add_le_add old fresh))

theorem priced (h : Retains f g π) (link : P → E → Prop)
    (join : Attaches f g π link) (gate : I → List R → R → Prop)
    (layout : @Replay.layout _ _ _ (big) inferInstance enum b)
    (order : Replay.randomOrder sh) :
    probability ((big).trials sh) (failure f d pre nonce o gate) ≤
      probability ((small).trials sh) (failure g (project π d) pre nonce o gate) +
      price q m b (Fintype.card N) (Fintype.card W) +
      probability ((big).trials sh) (clash f d pre nonce o link) ∧
    mean ((big).trials sh) (big).executions ≤
        1 + ((b.multiplicity * (q+(m+1)) : ℕ) : Cost) := by
  obtain ⟨effort,cost⟩ := resources f d pre nonce o b sh layout order
  exact ⟨(transfer f g π d pre nonce o link sh h join gate).trans
    (add_le_add (add_le_add le_rfl cost) le_rfl),effort⟩

end
end CredProofs.ReplayExtension
