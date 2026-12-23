import CredProofs.Model.Family

/-! §VII.A and App. C. Signed coordinates are different from slots.
    These data require no choice of transcript, signer or byte encoding. App. C (cores), annexes/cores.tex. App. D (recovery), annexes/recovery.tex. -/
namespace CredProofs.Schemes

/-- §VII.A, eq:tagged-reuse and App. C.C. Ordered layouts on six positions. -/
structure Layout (n k : Nat) where
  disclosed : Fin 6
  positions : Fin n → Fin 6
  date : Fin n
  coefficients : Fin k → Fin n

/-- App. C.B, range only. -/
def rangeOnly : Layout 2 0 := ⟨0, ![1,2], 0, Fin.elim0⟩

/-- App. C.C, the two seeds are disjoint from the range position. -/
def disjoint : Layout 3 2 := ⟨0, ![1,2,3], 0, ![1,2]⟩

/-- §VII.A, eq:tagged-reuse, second coefficient shares the range slot. -/
def overlap : Layout 2 2 := ⟨0, ![1,2], 0, ![1,0]⟩

/-- App. C.B, conditions on the common range-only input. -/
def rangeInput (m : Fin 6 → Nat) : Prop :=
  m 1 = 1 ∧ m 2 ≠ m 1 ∧ m (rangeOnly.positions rangeOnly.date) ≤ 40176

/-- App. C.C, conditions on the common disjoint input, before scheme-specific tests. -/
def separateInput (m : Fin 6 → Nat) : Prop :=
  m 1 = 7 ∧ m 2 ≠ 0 ∧ m 3 ≠ 0 ∧ m 2 ≠ m 3

/-- App. D.A, fixed five-attribute records and a changing range request. -/
def meets (m : Fin 5 → Nat) (lo hi : Nat) : Prop :=
  let j : Fin 2 → Fin 5 := ![2,3]
  lo ≤ m (j 1) ∧ m (j 1) ≤ hi

/-- App. C.A, raw agreement requires injective encoding on the declared domain. -/
def faithful {Raw Scalar : Type} (ok : Raw → Prop) (encode : Raw → Scalar) : Prop :=
  ∀ x y, ok x → ok y → encode x = encode y → x = y

/-- §VII.C, holder public point and the entire vector must share a row. -/
def sameRow {G M : Type} {n : Nat} (rows : List (G × (Fin n → M))) (holder : G)
    (m : Fin n → M) : Prop := (holder,m) ∈ rows

end CredProofs.Schemes
