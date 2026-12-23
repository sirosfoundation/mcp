import Audit.Sanity.Coins
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Model.Examples
-- POS Ex.visibleFailure
example : instance% (fun h : Ex.visibleFailure => h true) := by
  dsimp only
  refine ⟨?_,?_,law _⟩
  · intro p
    change probability (fair >>= fun a => fair >>= fun _ => pure a) p =
      probability (fair >>= pure) p
    rw [toss,toss,toss,toss]
    simp only [ENNReal.add_div, ENNReal.add_halves]
  · classical
    rw [toss]
    unfold appendBit
    rw [toss,toss]
    norm_num
    rw [ENNReal.inv_two_add_inv_two, one_div]

-- POS Ex.retry
example : Ex.retry := by
  classical
  unfold Ex.retry
  dsimp only
  constructor
  · change probability (fair >>= fun a => fair >>= fun b => pure b) (· = false) = _
    rw [toss]
    change (probability fair (· = false) + probability fair (· = false))/2 = _
    rw [fairEq,ENNReal.add_div,ENNReal.add_halves]
  · simp only [retry,Oracle.step,Oracle.lookup,pure_bind,bind_assoc]
    rw [toss]
    simp [Function.update,pure_bind]
    have eq : probability ((fun a => (a,a)) <$> fair) (fun x => x.1 = false ∧ x.2 = false) =
        (2 : Cost)⁻¹ := by
      unfold probability
      rw [prEvent_map]
      simp only [and_self]
      exact fairEq false
    rw [eq,ENNReal.inv_two_add_inv_two,one_div]
-- POS Ex.labelChoice
example : instance% (fun h : Ex.labelChoice => h 0) := by
  constructor
  · intro ctx b
    simpa using distOne (labelled 0 b (fun _ => ctx)) (labelled 0 false (fun _ => ctx))
  · apply apart
    intro eq
    exact (show false ≠ true by decide) (congrArg Prod.snd eq)
end Sanity
