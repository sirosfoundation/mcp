import CredProofs.Security.Concrete.Slots
import CredProofs.Security.Honest.Wide

/-! App. D. Actual uniform 384-bit answers. A fixed residue and the quotient together determine the word. -/
namespace CredProofs.Security.Concrete.WideWords
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Honest Concrete.Scalars
noncomputable section
variable {A I R S T N P E : Type} {q m : Nat} {o : Oracle A Word}

def ell : Nat := (2^192 * 2^192 - 1) / scalarOrder + 1

theorem exact_width : ell = 751432222019733946777019515646767042260 := by decide

theorem uniform_fin (k : Nat) (x : Fin (k+1)) :
    probability (ProbComp.uniformFin k) (· = x) = (Fintype.card (Fin (k+1)) : Cost)⁻¹ := by
  rw [probability,ProbComp.prEvent_uniformFin]
  have sz (d : DecidablePred (fun z : Fin (k+1) => z = x)) :
      @Finset.filter _ (fun z : Fin (k+1) => z = x) d Finset.univ = {x} := by
    ext z
    simp
  rw [sz]
  simp

theorem uniform_word : Schemes.uniform word := by
  intro x
  have t := uniform_fin (2^192 * 2^192 - 1) x
  rw [Fintype.card_fin] at t
  unfold Word
  rw [Fintype.card_fin]
  conv_rhs at t => rw [show 2^192*2^192-1+1 = (2^192*2^192 : Nat) by decide]
  exact t

theorem wordCover (w : Word) :
    Replay.cover ell (fun v => ¬Readers.compatible (decode (F:=Fr)) w v) := by
  let build (j : Fin ell) : Word :=
    let x := w.val % scalarOrder + scalarOrder * j.val
    if h : x < 2^192*2^192 then ⟨x,h⟩ else 0
  refine ⟨List.ofFn build,by simp,?_⟩
  intro v hv
  have eq : (w.val : Fr) = (v.val : Fr) := of_not_not hv
  have rem : w.val % scalarOrder = v.val % scalarOrder := by
    simpa only [Fr,ZMod.val_natCast] using congrArg ZMod.val eq
  have small : v.val ≤ 2^192*2^192-1 := Nat.le_pred_of_lt v.isLt
  let j : Fin ell := ⟨v.val / scalarOrder,Nat.lt_succ_of_le (Nat.div_le_div_right small)⟩
  rw [List.mem_ofFn]
  refine ⟨j,?_⟩
  have same : w.val % scalarOrder + scalarOrder * j.val = v.val := by
    rw [rem]
    exact Nat.mod_add_div v.val scalarOrder
  simp [build,same]

theorem singleton {X Y : Type} {n : Nat} (hn : 1 ≤ n) (p : X → Prop)
    (a : Y) (pick : Y → X) (unique : ∀ i, p i → i = pick a) : Replay.cover n p :=
  ⟨[pick a],hn,fun i h => List.mem_singleton.mpr (unique i h)⟩

end

end CredProofs.Security.Concrete.WideWords
