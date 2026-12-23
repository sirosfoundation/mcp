import CredProofs.Lemmas.Probability.Separated
import CredProofs.Theory.Reuse.Coins

/-! §VI.D. Fixing an opening in the member game and sampling it in the presentation give different quantifier orders. -/
namespace CredProofs.Theory.Reuse.Opening
open OracleComp ENNReal Model Model.Installation Primitives

open Model.Examples Lemmas.Probability.Distance Lemmas.Probability.Separated
abbrev f := singleton constant (fun _ => True)
def q := question constant (fun _ => True)
def w := witness constant (fun _ => True) (fun _ _ => True) ()
def stmt : Statement f Bool := (false,q)
def slot : Fin 1 := 0
def localInput := f.project q (fun _ => ()) slot
def localWitness (b : Bool) : f.LocalWitness slot := ⟨fun _ => (),fun _ => b,()⟩

theorem valid : bit.eligible false stmt w :=
  ⟨⟨rfl,Coins.wellformed _,trivial⟩,trivial,by simp [stmt,q,question],fun _ => trivial⟩

theorem full_law (x : Statement f Bool) (v : Witness f (authentication constant (fun _ _ => True))) :
    bit.real x v =ᵈ bit.simulated bitSim x := by
  let row := fun ρ : Bool => Fin.cases (motive := fun _ : Fin 1 => Bool) ρ (fun i => Fin.elim0 i)
  let ans := fun ρ : Bool => Fin.cases (motive := fun _ : Fin 1 => Option Bool)
    (some (row ρ (x.2.slots slot (0 : Fin 1)))) (fun i => Fin.elim0 i)
  have he : ans = fun ρ _ => some ρ := by
    funext ρ
    unfold ans
    rw [Coins.answer,show x.2.slots slot (0 : Fin 1) = (0 : Fin 1) from Subsingleton.elim _ _]
    rfl
  change (fair >>= fun ρ => pure
    (((),(),fun _ => ()),(fun _ => ()),some (),ans ρ) : Law bit.View) =ᵈ _
  rw [he]
  exact EvalDistEq.rfl

theorem accurate : bit.Accurate bitSim 0 := by
  intro _ x v _
  rw [distance_congr (full_law x v) EvalDistEq.rfl,distance_self]

theorem separated :
    distance ((bit.members slot).real () localInput (localWitness false))
      ((bit.members slot).real () localInput (localWitness true)) = 1 := by
  apply extreme _ _ (fun z => z.2 = some false)
  · exact (prEvent_eq_one_iff _ _).mpr fun z hz => by
      have h := eq_of_mem_support_pure ((),some false) (y := z) hz
      cases h
      rfl
  · exact (prEvent_eq_zero_iff _ _).mpr fun z hz => by
      have h := eq_of_mem_support_pure ((),some true) (y := z) hz
      cases h
      exact fun he => Bool.noConfusion (Option.some.inj he)

theorem separation : Paper.«Prop».bit := by
  refine ⟨valid,accurate,?_⟩
  intro sim
  obtain ⟨b,h⟩ := worst (fun b => (bit.members slot).real () localInput (localWitness b))
    separated ((bit.members slot).simulated sim () localInput)
  exact ⟨b,⟨trivial,fun _ => rfl⟩,h⟩

end CredProofs.Theory.Reuse.Opening
