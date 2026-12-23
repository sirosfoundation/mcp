import CredProofs.Security.Predicates.Weights

/-! §VII.A. Each digit gives two linear equations. A nonbinary digit returns the nonzero relation computed by the reader. -/
namespace CredProofs.Security.Predicates.Digits
open OracleComp ENNReal Schemes Primitives

open Schemes.Date
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : Nat}

theorem rows (g h : G) (p q : Transcript F G n)
    (same : first g h p = first g h q) (ne : p.1 ≠ q.1) (i : Fin (n+1)) :
    let z := (p.1-q.1)⁻¹ • (p.2.2 i - q.2.2 i)
    z.1 • g + z.2.1 • h = p.2.1 i ∧
    z.1 • p.2.1 i + z.2.2 • h = p.2.1 i := by
  simp only [first,Prod.mk.injEq] at same
  obtain ⟨eq,a,b⟩ := same
  rw [← eq] at a b
  have ha := congrFun a i
  have hb := congrFun b i
  have h₁ : ((p.2.2 i).1 - (q.2.2 i).1) • g +
      ((p.2.2 i).2.1 - (q.2.2 i).2.1) • h = (p.1 - q.1) • p.2.1 i := by
    calc
      _ = ((p.2.2 i).1 • g + (p.2.2 i).2.1 • h - p.1 • p.2.1 i) -
          ((q.2.2 i).1 • g + (q.2.2 i).2.1 • h - q.1 • p.2.1 i) +
          (p.1 - q.1) • p.2.1 i := by module
      _ = _ := by rw [ha,sub_self,zero_add]
  have h₂ : ((p.2.2 i).1 - (q.2.2 i).1) • p.2.1 i +
      ((p.2.2 i).2.2 - (q.2.2 i).2.2) • h = (p.1 - q.1) • p.2.1 i := by
    calc
      _ = (((p.2.2 i).1-p.1) • p.2.1 i + (p.2.2 i).2.2 • h) -
          (((q.2.2 i).1-q.1) • p.2.1 i + (q.2.2 i).2.2 • h) +
          (p.1 - q.1) • p.2.1 i := by module
      _ = _ := by rw [hb,sub_self,zero_add]
  dsimp only [Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,smul_eq_mul]
  simp only [mul_smul,← smul_add,h₁,h₂,inv_smul_smul₀ (sub_ne_zero.mpr ne),and_self]

theorem relation (g h d : G) (a b u : F) (e : a • g + b • h = d)
    (r : a • d + u • h = d) : (a * (1-a)) • g + ((1-a)*b-u) • h = 0 := by
  subst d
  calc
    _ = (a • g + b • h) - (a • (a • g + b • h) + u • h) := by module
    _ = 0 := by rw [r,sub_self]

theorem read [DecidableEq F] (lo hi : Nat) (point g h : G) (p q : Transcript F G n)
    (ok : compatible lo hi point g h p q) :
    explains g h point lo hi (Date.read lo hi p q) := by
  obtain ⟨⟨hl,_,size,sum⟩,_,same,ne⟩ := ok
  let v := fun i => (p.1 - q.1)⁻¹ • (p.2.2 i - q.2.2 i)
  let β := weights n (hi-lo)
  let bad := fun i => decide ((v i).1 ≠ 0 ∧ (v i).1 ≠ 1)
  have each (i) : (v i).1 • g + (v i).2.1 • h = p.2.1 i ∧
      (v i).1 • p.2.1 i + (v i).2.2 • h = p.2.1 i := rows g h p q same ne i
  unfold Date.read
  cases e : (List.finRange (n+1)).find? bad with
  | some i =>
    have fail := List.find?_some e
    unfold bad at fail
    obtain ⟨h0,h1⟩ := of_decide_eq_true fail
    change explains g h point lo hi (match (List.finRange (n+1)).find? bad with
      | some i => .inr ((v i).1 * (1 - (v i).1), (1 - (v i).1) * (v i).2.1 - (v i).2.2)
      | none => .inl (lo + ∑ i, if (v i).1 = 1 then β i else 0,
          ∑ i, (β i : F) * (v i).2.1))
    rw [e]
    exact ⟨mul_ne_zero h0 (sub_ne_zero.mpr (Ne.symm h1)),
      relation g h _ _ _ _ (each i).1 (each i).2⟩
  | none =>
    have bits (i) : (v i).1 = 0 ∨ (v i).1 = 1 := by
      have ei := List.find?_eq_none.mp e i (List.mem_finRange i)
      by_cases h0 : (v i).1 = 0
      · exact .inl h0
      · right
        by_contra h1
        exact ei (decide_eq_true ⟨h0,h1⟩)
    let off := ∑ i, if (v i).1 = 1 then β i else 0
    have le : off ≤ hi-lo := by
      refine le_trans ?_ (Weights.total size).le
      exact Finset.sum_le_sum fun i _ => by dsimp [β]; split <;> simp
    have val : (off : F) = ∑ i, (β i : F) * (v i).1 := by
      unfold off
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro i _
      rcases bits i with z|z <;> simp [z]
    change explains g h point lo hi (match (List.finRange (n+1)).find? bad with
      | some i => .inr ((v i).1 * (1 - (v i).1), (1 - (v i).1) * (v i).2.1 - (v i).2.2)
      | none => .inl (lo + off, ∑ i, (β i : F) * (v i).2.1))
    rw [e]
    refine ⟨Nat.le_add_right _ _, by omega, ?_⟩
    rw [Nat.cast_add,val,add_smul,add_assoc,Finset.sum_smul,Finset.sum_smul,← Finset.sum_add_distrib]
    refine Eq.trans ?_ (eq_sub_iff_add_eq'.mp sum)
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul,mul_smul,← smul_add,(each i).1]

end CredProofs.Security.Predicates.Digits
