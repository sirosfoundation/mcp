import CredProofs.Theory.Trees.Valid

/-! App. D.C. The leaves of a node's output. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Model.Trees

open OracleComp OracleSpec Rewinding

namespace Socket

open CredProofs.Model.Trees.Star

variable {M : ℕ} {Chal : Type} {P : ℕ} {α : Type}
  (T : (Fin P → Chal) → α) (R₀ : List (RoundData M Chal)) (idx : Fin M → α → Option (Fin P))
  (ver : Fin M → α → Chal → Bool)

theorem drop_succ_of_cons {m : ℕ} {ρ : RoundData M Chal} {R : List (RoundData M Chal)}
    (h : R₀.drop m = ρ :: R) : R₀.drop (m + 1) = R := by
  rw [← List.drop_drop, h]
  rfl

/-- **The subtree at a path prefix.** -/
theorem NodeValid.sub : ∀ (q : List ℕ) {m : ℕ} {c : Fin P → Chal} {f : List ℕ → α},
    NodeValid T R₀ idx ver (R₀.drop m) c f →
    ∃ c' f', NodeValid T R₀ idx ver (R₀.drop (m + q.length)) c' f' ∧ ∀ p, f (q ++ p) = f' p
  | [], m, c, f, h => ⟨c, f, by simpa using h, fun p => rfl⟩
  | a :: q, m, c, f, h => by
      cases hR : R₀.drop m with
      | nil =>
        rw [hR] at h
        refine ⟨c, fun _ => T c, ?_, fun p => h.1 _⟩
        have : R₀.drop (m + (a :: q).length) = [] := by
          rw [← List.drop_drop, hR, List.drop_nil]
        rw [this]
        exact ⟨fun _ => rfl, h.2⟩
      | cons ρ R =>
        rw [hR] at h
        have hR' := drop_succ_of_cons R₀ hR
        obtain ⟨j, -, f0, sel, rfl, h0, -, hsel, -⟩ := h
        have e : m + (a :: q).length = m + 1 + q.length := by simp; omega
        rw [e]
        cases a with
        | zero =>
          exact NodeValid.sub q (m := m + 1) (by rw [hR']; exact h0)
        | succ b =>
          by_cases hb : b < sel.length
          · obtain ⟨c', f', h', hf'⟩ := NodeValid.sub q (m := m + 1)
              (by rw [hR']; exact (hsel _ (List.getElem_mem hb)).2.2.2)
            refine ⟨c', f', h', fun p => ?_⟩
            simp only [List.cons_append, graft, List.getElem?_eq_getElem hb, Option.map_some,
              Option.getD_some]
            exact hf' p
          · obtain ⟨c', f', h', hf'⟩ := NodeValid.sub q (m := m + 1) (by rw [hR']; exact h0)
            refine ⟨c', f', h', fun p => ?_⟩
            simp only [List.cons_append, graft, List.getElem?_eq_none (not_lt.mp hb),
              Option.map_none, Option.getD_none]
            exact hf' p

/-- **Along child `0`, the node's own output.** -/
theorem NodeValid.zeros : ∀ {R : List (RoundData M Chal)} {c : Fin P → Chal} {f : List ℕ → α},
    NodeValid T R₀ idx ver R c f → ∀ n, f (List.replicate n 0) = T c
  | [], _, _, h, n => h.1 _
  | _ :: _, _, _, h, n => by
      obtain ⟨j, -, f0, sel, rfl, h0, -⟩ := h
      cases n with
      | zero => exact NodeValid.zeros h0 0
      | succ n => exact NodeValid.zeros h0 n

/-- **Every leaf is related to the node's own output.** -/
theorem NodeValid.rel (E : ℕ → α → α → Prop) (hrefl : ∀ m o, E m o o)
    (htrans : ∀ m o o' o'', E m o o' → E m o' o'' → E m o o'')
    (hmono : ∀ m o o', E (m + 1) o o' → E m o o')
    (hfork : ∀ m ρ R (c c' : Fin P → Chal) j, R₀.drop m = ρ :: R → (∀ k, k < j → c k = c' k) →
      idx ρ.entry (T c) = some j → idx ρ.entry (T c') = some j → E m (T c) (T c')) :
    ∀ (R : List (RoundData M Chal)) (m : ℕ) (c : Fin P → Chal) (f : List ℕ → α),
      R₀.drop m = R → NodeValid T R₀ idx ver R c f → ∀ p, E m (f p) (T c)
  | [], m, c, f, _, h, p => by rw [h.1 p]; exact hrefl m _
  | ρ :: R, m, c, f, hR, h, p => by
      have hR' := drop_succ_of_cons R₀ hR
      obtain ⟨j, hj, f0, sel, rfl, h0, -, hsel, -⟩ := h
      have h0' := NodeValid.rel E hrefl htrans hmono hfork R (m + 1) c f0 hR' h0
      rcases p with _ | ⟨_ | b, p⟩
      · exact hmono _ _ _ (h0' [])
      · exact hmono _ _ _ (h0' p)
      · by_cases hb : b < sel.length
        · obtain ⟨hne, -, hidx, hv⟩ := hsel _ (List.getElem_mem hb)
          have h1 := NodeValid.rel E hrefl htrans hmono hfork R (m + 1) _ _ hR' hv p
          have h2 := hfork m ρ R _ c j hR (fun k hk => Function.update_of_ne (ne_of_lt hk) _ _)
            hidx hj
          simp only [graft, List.getElem?_eq_getElem hb, Option.map_some, Option.getD_some]
          exact htrans _ _ _ _ (hmono _ _ _ h1) h2
        · simp only [graft, List.getElem?_eq_none (not_lt.mp hb), Option.map_none,
            Option.getD_none]
          exact hmono _ _ _ (h0' p)

end Socket

end CredProofs.Model.Trees
