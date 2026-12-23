import CredProofs.Security.Predicates.Weights

/-! App. C. The last nonzero weight fixes the total blinding. Each first message is independent of its own challenge. App. C (cores), annexes/cores.tex. -/
namespace CredProofs.Security.Predicates.Interval
open OracleComp ENNReal Schemes Primitives

open Schemes.Date
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : Nat}

theorem filling (w : Fin (n+1) → Nat) (ρ : F) (s : Fin n → F)
    (last : (w (Fin.last n) : F) ≠ 0) :
    ∑ i, (w i : F) * openings w ρ s i = ρ := by
  rw [Fin.sum_univ_castSucc]
  simp only [openings,Fin.snoc_castSucc,Fin.snoc_last,mul_div_cancel₀ _ last,add_sub_cancel]

theorem stable (g h : G) (bits : Fin (n+1) → Bool) (s : Fin (n+1) → F)
    (u : Responses F n) (c : F) :
    let play := answer g h (fun i => if bits i then 1 else 0) s u
    first g h (play c) = first g h (play 0) := by
  simp only [first,answer,Prod.mk.injEq,Prod.fst_add,Prod.snd_add,true_and]
  constructor
  · funext i
    module
  · funext i
    cases e : bits i <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;> module

theorem verify {W : Type} (decode : W → F) (w : W) (lo hi m : Nat) (g h : G)
    (ρ : F) (u : Fin n → F) (mask : Date.Responses F n)
    (hl : lo < hi) (hh : hi < 2^32) (ml : lo ≤ m) (mh : m ≤ hi)
    (size : n+1 = Nat.size (hi-lo))
    (nz : (weights n (hi-lo) (Fin.last n) : F) ≠ 0) :
    let play := make g h lo hi m ρ u mask
    accepts lo hi ((m : F) • g + ρ • h) g decode w (play (decode w)) ∧
    first g h (play (decode w)) = first g h (play 0) := by
  refine ⟨⟨⟨hl,hh,size,?_⟩,rfl⟩,stable g h _ _ mask _⟩
  let β := weights n (hi-lo)
  let b := digits n (hi-lo) (m-lo)
  have weighted : (∑ i, (β i : F) * (if b i then 1 else 0)) = ((m-lo : Nat) : F) := by
    have e := Weights.digits_value (v := m-lo) size (by omega)
    simpa [Nat.cast_sum,β,b] using congrArg (Nat.cast : Nat → F) e
  change ∑ i, (β i : F) • ((if b i then (1 : F) else 0) • g + openings β ρ u i • h) = _
  simp only [smul_add,← mul_smul,Finset.sum_add_distrib,← Finset.sum_smul,
    weighted,filling β ρ u nz,Nat.cast_sub ml]
  module

end CredProofs.Security.Predicates.Interval
