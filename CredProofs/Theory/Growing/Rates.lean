import CredProofs.Theory.Growing.Bits

/-! Scope of the mechanized statements. Uniform means over all occurrences,
including the credential component and allowing a suite with no predicates. -/
namespace CredProofs.Theory.Growing
open OracleComp OracleSpec ENNReal
noncomputable section

def Small (f : Nat → Cost) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n ≥ N, (n : Cost)^k * f n ≤ 1

def Polynomial (p : Nat → Nat) : Prop :=
  ∃ d N : Nat, ∀ n ≥ N, p n ≤ n^d

variable {f g : Nat → Cost}

theorem Small.mono (h : Small g) (le : ∀ n, f n ≤ g n) : Small f := by
  intro k
  obtain ⟨N,hN⟩ := h k
  exact ⟨N,fun n hn => (mul_le_mul_right (le n) _).trans (hN n hn)⟩

theorem Small.add (h : Small f) (j : Small g) : Small (fun n => f n + g n) := by
  intro k
  obtain ⟨N,hN⟩ := h (k+1)
  obtain ⟨M,hM⟩ := j (k+1)
  refine ⟨max 2 (max N M),fun n hn => ?_⟩
  have two : (2 : Cost) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : Cost) ≠ 0) (by simp)).mp
  calc
    _ ≤ (n : Cost) * ((n : Cost)^k * (f n + g n)) := mul_le_mul_left two _
    _ = (n : Cost)^(k+1) * f n + (n : Cost)^(k+1) * g n := by
      rw [← mul_assoc, ← pow_succ', mul_add]
    _ ≤ 1+1 := add_le_add (hN n (by omega)) (hM n (by omega))
    _ = 2*1 := by norm_num

theorem Small.polynomial {p : Nat → Nat} (h : Small f) (hp : Polynomial p) :
    Small (fun n => (p n : Cost) * f n) := by
  obtain ⟨d,M,hm⟩ := hp
  intro k
  obtain ⟨N,hN⟩ := h (k+d)
  refine ⟨max M N,fun n hn => ?_⟩
  have hp' : (p n : Cost) ≤ (n : Cost)^d := by exact_mod_cast (hm n (by omega))
  rw [← mul_assoc]
  have ok := hN n (by omega)
  rw [pow_add] at ok
  exact (mul_le_mul_left (mul_le_mul_right hp' _) _).trans ok

/-- An arithmetic mean is the expectation at an independent uniform index. -/
def avg {m : Nat} (v : Fin (m+1) → Cost) : Cost :=
  (∑ i, v i) / ((m+1 : Nat) : Cost)

theorem index_mean {m : Nat} (v : Fin (m+1) → Cost) :
    mean (uniform (Fin (m+1))) v = avg v := by
  let : SampleableType (Fin (m+1)) := SampleableType.ofFintype _
  unfold mean avg
  rw [tsum_fintype,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm]
  congr 1
  have H : (Finset.univ.filter fun j => j = i) = {i} := by ext; simp
  simp [uniform, probability, H, one_div]

theorem scale {m : Nat} (v : Fin (m+1) → Cost) :
    ((m+1 : Nat) : Cost) * avg v = v 0 + ∑ i : Fin m, v i.succ := by
  rw [avg,ENNReal.mul_div_cancel (by simp) (by simp),Fin.sum_univ_succ]

end
end CredProofs.Theory.Growing
