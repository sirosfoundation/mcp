import CredProofs.Security.Honest.Mask
import CredProofs.Security.Predicates.Interval

/-! App. C. The two native verification checks use the same prepared front as the credential. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Honest.Predicates
open OracleComp ENNReal Schemes Primitives

open Schemes.Honest Lemmas.Probability.Rate
variable {F G N D : Type} [Field F] [AddCommGroup G] [Module F G] {pm : Bool}

def pass (z : Status) : Prop := z.released ∧ z.verified

theorem date (u : Request F G N D pm) (m : Fin 6 → Nat) (ok : u.eligible m)
    (n : N) (ρ : Fin (width pm) → F) (initial : Fin u.digits → F)
    (random : Date.Responses F u.digits) (w : Word) :
    let f := u.front n (encode F m) ρ
    let i := firstSlot pm
    let a := Date.make u.g u.h u.lo u.hi (m 1) (ρ i) initial random
    let addr := Date.payload f.context f.digest n u.lo u.hi (f.commitments i) u.g u.h
    Date.accepts u.lo u.hi (f.commitments i) u.g decode w (a (decode w)) ∧
      addr (a 0) = addr (a (decode w)) := by
  obtain ⟨_,_,_,_,hl,hh,hm,hM,size,last⟩ := ok
  obtain ⟨check,e⟩ := Security.Predicates.Interval.verify decode w _ _ _ u.g u.h
    (ρ (firstSlot pm)) initial random hl hh hm hM size last
  constructor
  · cases pm <;> exact check
  · dsimp only [Date.payload]
    rw [e]

theorem predicates [Fintype F] (u : Request F G N D pm) (d : Coins F N) (m : Fin 6 → Nat)
    (ok : u.eligible m) (unif : uniform d.field) (n : N) (ρ : Fin (width pm) → F) :
    probability (u.predicates d m n ρ) pass =
      (1 - (Fintype.card F : Cost)⁻¹)^pm.toNat := by
  unfold Request.predicates
  apply toss
  intro initial _
  apply toss
  intro random _
  apply toss
  intro w _
  have check := date u m ok n ρ initial random w
  cases pm with
  | false =>
    rw [show false.toNat = 0 from rfl,pow_zero]
    apply prEvent_eq_one_of_forall_mem_support
    intro z hz
    rw [eq_of_mem_support_pure _ hz]
    exact ⟨trivial,check⟩
  | true =>
    have valid := ok.1
    simp only [ite_true] at valid
    obtain ⟨_,_,_,_,real⟩ := valid
    rw [show true.toNat = 1 from rfl,pow_one]
    refine Eq.trans ?_ (Mask.mask u.g u.h u.scope u.z d.field unif real.1)
    apply decide_at
    intro coins _ out hz
    simp only [possible,mem_support_bind_iff,
      mem_support_pure_iff] at hz
    obtain ⟨word',_,rfl⟩ := hz
    let v := encode F m
    let witness := fun j => (v (offset true (seeds true j)).succ,ρ (seeds true j))
    obtain ⟨addr,pass⟩ := Mask.accepts u.g u.h u.scope u.base u.z coins witness word' real
    refine ⟨fun h => h.1,fun h => ⟨h,check,?_,pass h⟩⟩
    simp only [Pseudonym.payload,Prod.mk.injEq,true_and]
    exact addr

end CredProofs.Security.Honest.Predicates
