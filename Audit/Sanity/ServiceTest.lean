import Audit.Sanity.Support
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

def o : Oracle Unit Unit := ⟨inferInstance,pure ()⟩
def service : Service o := ⟨1,Unit,Unit,Unit,Unit,Unit,Bool,fun _ => pure ((),()),
  fun _ => true,fun _ => pure (some ()),fun _ _ _ _ t => pure (true,t)⟩
def mode (ready : Bool) : service.Simulation :=
  ⟨fun _ => pure ready,fun _ _ t => pure (true,t)⟩
def limits : Limits := ⟨0,1,0,1,0⟩
def calls : service.Strategy Unit 4 :=
  pure (.inr (.reserve (0 : Fin 1) (),fun _ => pure (.inr (.display (0 : Fin 1) (),fun _ =>
    pure (.inr (.corrupt (0 : Fin 1),fun _ => pure (.inr (.corrupt (0 : Fin 1),fun _ => pure ()))))))))
def result : service.Journal :=
  ⟨fun _ => .disclosed () (),fun _ => none,[()],[()],[()],0,1,0,1,1,false,[((),(),fun _ => none)],[true]⟩
def obs : service.Strategy Bool 1 :=
  pure (.inr (.reserve (0 : Fin 1) (),fun r => pure (match r with
    | .inr (.inl (_,ok)) => ok
    | _ => false)))
def zfee : service.Request → service.Nonce → Table Unit Unit → Cost := fun _ _ _ => 0
theorem zeroBill {T : Type} {n : Nat} (p : service.Strategy T n) : service.charge limits p zfee = 0 := by
  unfold Service.charge mean
  simp [zfee]
theorem once (z) (hz : possible (service.execute limits (some (mode true)) 4 service.start calls) z) :
    z.2.calls = 1 ∧ z.2.successes = z.2.entitled := by
  have eq := OracleComp.eq_of_mem_support_pure (α := Option Unit × service.Journal)
    (some (),{result with cells := Function.update (Function.update service.start.cells (0 : Fin 1) (.live () () none)) (0 : Fin 1) (.disclosed () ())}) (y := z) hz
  cases eq
  exact ⟨rfl,rfl⟩
-- POS Lem.supplementCap
example : instance% (fun h : Lem.supplementCap => h service limits (pure ())
    (fun _ _ => mode true) 4 calls) := by
  refine ⟨fun _ _ => rfl,?_⟩
  intro z hz
  let r : Option Unit × service.Journal := (some (),{result with cells := Function.update (Function.update service.start.cells (0 : Fin 1) (.live () () none)) (0 : Fin 1) (.disclosed () ())})
  have eq := OracleComp.eq_of_mem_support_pure
    (α := Nat × List service.Request × Option (Option Unit × service.Journal))
    (2,[(),()],some r) (y := z) hz
  cases eq
  refine ⟨by decide,(),(),?_,?_,?_,rfl,rfl⟩
  · change possible (pure ()) ()
    simp [possible]
  · change possible (pure (some ())) (some ())
    simp [possible]
  · exact (show possible (pure _) _ from by simp [possible,r,result,Service.start];rfl)

-- POS Th.multiuser
example : instance% (fun h : Th.multiuser => h service limits (mode true) 0 zfee 4 calls) := by
  refine ⟨fun _ _ => ⟨pure (),law _,le_of_eq (dd _)⟩,
    fun _ _ _ _ _ _ _ _ _ _ => le_of_eq (dd _),?_,?_,?_⟩
  · exact (le_of_eq (dd _)).trans zero_le
  · intro z hz
    exact ⟨le_of_eq (once z hz).1,(once z hz).2⟩
  · intro _ z hz
    have eq := OracleComp.eq_of_mem_support_pure (α := Option Unit × service.Journal)
      (some (),{result with cells := Function.update (Function.update service.start.cells
        (0 : Fin 1) (.live () () (some ()))) (0 : Fin 1) (.disclosed () ())}) (y := z) hz
    cases eq
    exact ⟨[],le_rfl,fun _ h => by contradiction⟩

-- NEG Th.multiuser
example : drop% 1 (fun h : Th.multiuser => h service limits (mode false) 0 zfee 1 obs) := by
  refine ⟨?_,fun _ _ _ _ _ _ _ _ _ _ => le_of_eq (dd _),?_⟩
  · intro h
    obtain ⟨d,hde,_⟩ := h () rfl
    have e : probability (pure (some ())) (· = none) =
        probability (pure (none : Option Unit)) (· = none) := hde (· = none)
    simp at e
  · intro h
    have eq : distance (service.phase limits none obs) (service.phase limits (some (mode false)) obs) = 1 := by
      apply apart
      intro contra
      exact (show true ≠ false by decide) (Option.some.inj (congrArg Prod.fst contra))
    have no := h.1
    rw [eq,zeroBill,mul_zero,zero_add] at no
    exact one_ne_zero (le_antisymm no zero_le)
end Sanity
