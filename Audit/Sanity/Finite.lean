import Audit.Sanity.Coins
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Model.Examples Installation
def bv := witness constant (fun _ => True) (fun _ _ => True) ()
def bq := question constant (fun _ => True)
def bX : Statement (singleton constant (fun _ => True)) Bool := (false,bq)
def localHead : (bit.members (0 : Fin 1)).Simulator := ⟨pure (),fun _ _ _ => pure (some false)⟩
def bx := (singleton constant (fun _ => True)).project bq (fun _ => ()) (0 : Fin 1)
def bl : (singleton constant (fun _ => True)).LocalWitness (0 : Fin 1) :=
  ⟨fun _ => (),fun _ => true,()⟩
-- POS Prop.bit
example : bit.eligible false bX bv ∧
    distance (bit.real bX bv) (bit.simulated bitSim bX) = 0 ∧
    (singleton constant (fun _ => True)).localRelation () (0 : Fin 1) bx bl ∧
    distance ((bit.members (0 : Fin 1)).real () bx bl)
      ((bit.members (0 : Fin 1)).simulated localHead () bx) = 1 := by
  refine ⟨⟨⟨rfl,⟨List.nodup_nil,Function.injective_id,by simp [bX,bq,question],
    fun _ => ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j,trivial⟩⟩,trivial⟩,
    trivial,by simp [bX,bq,question],fun _ => trivial⟩,?_,⟨trivial,fun _ => rfl⟩,?_⟩
  · apply zeroDist
    intro p
    change probability (bit.real bX bv) p = probability (bit.simulated bitSim bX) p
    let ans := fun (a : Bool) => Fin.cases (motive := fun _ : Fin 1 => Option Bool)
      (some a) (fun i => Fin.elim0 i)
    have h : ans = fun a _ => some a := by
      funext a i; fin_cases i; rfl
    change probability (fair >>= fun b => pure
      (((),(),fun _ => ()),(fun _ => ()),some (),ans b)) p = _
    rw [h]; rfl
  · apply apart; intro he
    exact (show (some true : Option Bool) ≠ some false by decide) (congrArg Prod.snd he)

def fq := question xorCommit (fun _ => True)
def fx : Statement (singleton xorCommit (fun _ => True)) Bool := (false,fq)
def fw (b : Bool) := witness xorCommit (fun _ => True) (fun _ v => true = true ∨ v = true) b
def previous := witness xorCommit (fun _ => True) (fun _ v => false = true ∨ v = true) true
def disclosure (z : (flag true).View) : Prop := z.2.2.2 (0 : Fin 1) = some false
theorem revealed (b : Bool) :
    probability ((flag true).real fx (fw b)) disclosure = (if b = false then 1 else 0) := by
  classical
  let ans := Fin.cases (motive := fun _ : Fin 1 => Option Bool)
    (some b) (fun i => Fin.elim0 i)
  change probability (fair >>= fun u => fair >>= fun a => (pure
     ((u,(),fun _ => ()),(fun _ => b ^^ a),some (),ans) : Law (flag true).View)) disclosure = _
  rw [toss,toss,toss]
  have see (u a : Bool) : disclosure ((u,(),fun _ => ()),(fun _ => b ^^ a),some (),ans) ↔ b = false :=
    ⟨fun h => Option.some.inj h, fun h => congrArg some h⟩
  simp only [atPoint,see,ENNReal.add_div,ENNReal.add_halves]

-- POS Prop.flag
example : (flag false).eligible false fx previous ∧
    (∀ b, (flag true).eligible false fx (fw b)) ∧
    distance ((flag true).real fx (fw false)) ((flag true).real fx (fw true)) = 1 := by
  have wf : (singleton xorCommit (fun _ => True)).WellFormed fq :=
    ⟨List.nodup_nil,Function.injective_id,by simp [fq,question],
     fun _ => ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j,trivial⟩⟩
  exact ⟨⟨⟨rfl,wf,trivial⟩,Or.inr rfl,by simp [fx,fq,question],fun _ => trivial⟩,
    fun _ => ⟨⟨rfl,wf,trivial⟩,Or.inl rfl,by simp [fx,fq,question],fun _ => trivial⟩,
    byEvent _ _ disclosure (revealed false) (revealed true)⟩
end Sanity
