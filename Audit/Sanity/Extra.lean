import Audit.Sanity.Private
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Installation
theorem noRest : s.predicateFailure x w = 0 := by
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  intro r hr
  have eq := OracleComp.eq_of_mem_support_pure ((),msg,(fun _ => ()),ans) (y := r) hr
  cases eq
  exact fun bad => bad (fun i => ⟨false,wins i,trivial⟩)
theorem noLoss : s.failure () x w = 0 := le_antisymm (reliable _ _ _ ok) zero_le

-- POS Lem.split
example : instance% (fun h : Lem.split => h s () x w) := by
  refine ⟨ok,?_⟩
  rw [noLoss,noRest,zero_add]
  symm
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  intro r hr
  have eq := OracleComp.eq_of_mem_support_pure (((),(),fun _ => ()),msg,some false,ans) (y := r) hr
  cases eq
  exact fun h => h.2 ⟨false,rfl,trivial⟩
-- POS Lem.stages
example : instance% (fun h : Lem.stages => h s () x w) := by
  refine ⟨ok,?_,?_⟩
  · rw [noLoss]
    apply (OracleComp.prEvent_eq_zero_iff _ _).2
    intro r hr
    have eq := OracleComp.eq_of_mem_support_pure
      (((),msg,msg),((),some false),(fun _ => ()),ans) (y := r) hr
    cases eq
    exact fun bad => bad ⟨ok.1,⟨false,rfl,trivial⟩,fun i => ⟨false,wins i,trivial⟩⟩
  · intro _ _ _; rw [noLoss]; exact zero_le

-- POS Lem.suffix
example : instance% (fun h : Lem.suffix => h (pure (true,())) (pure true) (fun z => pure z.1)
    pure (fun _ => True) (fun b => b = true)) := by
  classical
  simp

def bare : Commitment := ⟨Bool,Unit,Unit,Bool,pure (),pure (),fun _ m _ => m⟩
def singleF : Family bare 2 2 :=
  ⟨Unit,1,fun _ => ⟨1,Unit,Unit,fun _ _ _ => True,fun _ _ _ _ => True⟩⟩
def m : singleF.Members := fun _ =>
  ⟨Unit,Unit,pure (),fun _ _ _ _ => pure (some ()),fun _ _ _ _ _ => True⟩
def openSide : Side singleF m :=
  ⟨Unit,⟨Unit,Unit,Unit,fun _ _ => True,fun _ _ _ => True,
    Unit,pure ((),()),fun _ _ _ => pure (some (),()),fun _ _ _ _ => True⟩,fun _ _ => True,
    ⟨Unit,Unit,pure (),fun _ _ _ _ => pure (some ()),fun _ _ _ _ _ => True⟩⟩
def pick : singleF.Request := ⟨[],id,(),fun _ _ => (0 : Fin 2),fun _ => ()⟩
def record (b : Bool) : openSide.Input pick := ⟨(),(),⟨![true,b],(),fun _ => ()⟩⟩
theorem valid (b : Bool) : openSide.valid (record b) :=
  ⟨⟨trivial,⟨List.nodup_nil,Function.injective_id,by simp [pick],
    fun _ => ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j,trivial⟩⟩,trivial⟩,
    trivial,by simp [pick],fun _ => trivial⟩
-- NEG Cor.selected
example : drop% 4 (fun h : Cor.selected => h openSide openSide pick (record false) (record true)) := by
  refine ⟨valid _,valid _,⟨rfl,fun _ _ => rfl⟩,?_,?_⟩
  · intro hide
    have h : probability (pure ((),true)) (fun r => r.2 = true) =
        probability (pure ((),false)) (fun r => r.2 = true) := hide true false (fun r => r.2 = true)
    simp at h
  · intro good
    have h := good.1 (fun z => z.2.1 (1 : Fin 2) = true)
    have h' : probability (pure ((), (![true,true] : Fin 2 → Bool), (fun _ : Fin 1 => ()), (fun _ : Fin 1 => some ())))
          (fun z => z.2.1 1 = true) =
        probability (pure ((), (![true,false] : Fin 2 → Bool), (fun _ : Fin 1 => ()), (fun _ : Fin 1 => some ())))
          (fun z => z.2.1 1 = true) := h
    simp at h'
end Sanity
