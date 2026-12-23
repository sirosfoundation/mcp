import CredProofs.Primitives.Oracle

/-! §VII.A, Appendix B. DATE with indexed digits. See Evidence/Provenance.tsv for the source and changes. -/
namespace CredProofs.Schemes.Date
open CredProofs.Primitives
noncomputable section

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {n : Nat}
/-- §VII.A, Appendix B, DATE with indexed digits · Responses. -/
abbrev Responses (F : Type) (n : Nat) := Fin (n+1) → F × F × F
/-- §VII.A, Appendix B, DATE with indexed digits · Transcript. -/
abbrev Transcript (F G : Type) (n : Nat) := F × (Fin (n+1) → G) × Responses F n

/-- §VII.A, Appendix B, powers of two and the final remainder weight. -/
def weights (n width : Nat) : Fin (n+1) → Nat :=
  Fin.snoc (fun i : Fin n => 2^i.val) (width - 2^n + 1)

/-- §VII.A, Appendix B, split the shifted value at the leading bit. -/
def digits (n width v : Nat) : Fin (n+1) → Bool :=
  let high := decide (2^n ≤ v)
  let rest := if high then v - (width - 2^n + 1) else v
  Fin.snoc (fun i : Fin n => rest.testBit i.val) high

/-- §VII.A, Appendix B, solve for the last blinding to preserve the original commitment. -/
def openings (β : Fin (n+1) → Nat) (ρ : F) (s : Fin n → F) : Fin (n+1) → F :=
  Fin.snoc s ((ρ - ∑ i, (β i.castSucc : F) * s i) / (β (Fin.last n) : F))

/-- §VII.A, Appendix B, the three response coordinates share the same digit. -/
def answer (g h : G) (b : Fin (n+1) → F) (s : Fin (n+1) → F)
    (u : Responses F n) (c : F) : Transcript F G n :=
  (c,fun i => b i • g + s i • h,fun i =>
    u i + (c * b i, c * s i, c * ((1 - b i) * s i)))

/-- §VII.A, Appendix B, recover the first message from the response and challenge. -/
def first (g h : G) (p : Transcript F G n) :=
  (p.2.1,fun i => (p.2.2 i).1 • g + (p.2.2 i).2.1 • h - p.1 • p.2.1 i,
    fun i => ((p.2.2 i).1 - p.1) • p.2.1 i + (p.2.2 i).2.2 • h)

/-- §VII.A, Appendix B, ordered logical challenge fields before serialization. -/
def payload {C D N : Type} (ctx : C) (digest : D) (nonce : N) (lo hi : Nat)
    (point g h : G) (p : Transcript F G n) :=
  (ctx,digest,nonce,lo,hi,point,first g h p)

/-- §VII.A, Appendix B, admissible integer width and the shifted group equation. -/
def shape (lo hi : Nat) (point g : G) (p : Transcript F G n) : Prop :=
  lo < hi ∧ hi < 2^32 ∧ n+1 = Nat.size (hi-lo) ∧
  ∑ i, (weights n (hi-lo) i : F) • p.2.1 i = point - (lo : F) • g

/-- §VII.A, Appendix B, DATE with indexed digits · accepts. -/
def accepts {W : Type} (lo hi : Nat) (point g : G) (decode : W → F)
    (w : W) (p : Transcript F G n) : Prop := shape lo hi point g p ∧ p.1 = decode w

/-- §VII.A, Appendix B, same public input, same first message and distinct scalars. -/
def compatible (lo hi : Nat) (point g h : G) (p q : Transcript F G n) : Prop :=
  shape lo hi point g p ∧ shape lo hi point g q ∧ first g h p = first g h q ∧ p.1 ≠ q.1

/-- §VII.A, Appendix B, recover a range opening or return the tested local relation. -/
def read [DecidableEq F] (lo hi : Nat) (p q : Transcript F G n) :
    (Nat × F) ⊕ (F × F) :=
  let v := fun i => (p.1 - q.1)⁻¹ • (p.2.2 i - q.2.2 i)
  let β := weights n (hi-lo)
  match (List.finRange (n+1)).find? (fun i => decide ((v i).1 ≠ 0 ∧ (v i).1 ≠ 1)) with
  | some i =>
    let z := v i
    .inr (z.1 * (1-z.1), (1-z.1) * z.2.1 - z.2.2)
  | none => .inl (lo + ∑ i, if (v i).1 = 1 then β i else 0,
      ∑ i, (β i : F) * (v i).2.1)

/-- §VII.A, Appendix B, test agreement on both the scalar and the original blinding. -/
def compareOpening [DecidableEq F] (op : F × F) : ((Nat × F) ⊕ (F × F)) → Option (F × F)
  | .inr z => some z
  | .inl (m,s) => if op = ((m : F),s) then none else some (op - ((m : F),s))

/-- §VII.A, Appendix B, one response to an oracle word on a legal date and tape. -/
def make (g h : G) (lo hi value : Nat) (ρ : F) (initial : Fin n → F)
    (mask : Responses F n) (c : F) : Transcript F G n :=
  let v := digits n (hi-lo) (value-lo)
  answer g h (fun i => if v i then 1 else 0)
    (openings (weights n (hi-lo)) ρ initial) mask c

/-- §VII.A, Appendix B, the two alternative tested results of the native reader. -/
def explains (g h point : G) (lo hi : Nat) : ((Nat × F) ⊕ (F × F)) → Prop
  | .inl (v,u) => lo ≤ v ∧ v ≤ hi ∧ (v : F) • g + u • h = point
  | .inr (x,y) => x ≠ 0 ∧ x • g + y • h = 0

end
end CredProofs.Schemes.Date
