-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Priv.BbsDatePredict
import Socket.Proofs.Priv.DateCompleteness

/-! # The two-entry group-level presentation in the socket layout -/

open OracleComp OracleSpec
open Star

namespace Socket.BbsDate.Profile

variable {F G G₂ : Type} [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  {u n : ℕ}

/-- The public parameters held fixed across the experiment. -/
structure Parameters (F G G₂ : Type) [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂]
    [Module F G₂] (u n : ℕ) where
  core : BbsDate.Statement F G G₂ u
  Y₁_nonzero : core.Y₁ ≠ 0
  lo : F
  bases : DateRange.Digits n F
  last_nonzero : bases (Fin.last n) ≠ 0

def rangeStmt (P : Parameters F G G₂ u n) (p : Nonzero G) : DateRange.Statement F G n :=
  DateRange.statementForCommitment P.core.Y₀ P.core.Y₁ P.lo P.bases P.last_nonzero
    (P.core.cyclic ⟨P.core.Y₁, P.Y₁_nonzero⟩) p

/-- The issued core witness and its date digits. The opening is refreshed at presentation. -/
structure Credential (F G : Type) (u n : ℕ) where
  core : BbsDate.Witness F G u
  bits : DateRange.Digits n Bool

noncomputable def opening (P : Parameters F G G₂ u n) (cred : Credential F G u n) (p : Nonzero G) : F :=
  ((commitmentOpeningEquiv P.core.Y₀ P.core.Y₁ (P.core.cyclic ⟨P.core.Y₁, P.Y₁_nonzero⟩)
    (cred.core.msg P.core.index)).symm p).val

abbrev Stmts (F G G₂ : Type) [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
    (u n : ℕ) : Fin 2 → Type := Fin.cases (BbsDate.Statement F G G₂ u) (fun _ => DateRange.Statement F G n)
abbrev Proofs (F G : Type) (u n : ℕ) : Fin 2 → Type :=
  Fin.cases (BbsDate.Proof F G u) (fun _ => DateRange.Proof F G n)
abbrev Firsts (G : Type) (n : ℕ) : Fin 2 → Type :=
  Fin.cases (BbsDate.First G) (fun _ => DateRange.First G n)
abbrev Witnesses (F G : Type) (u n : ℕ) : Fin 2 → Type :=
  Fin.cases (BbsDate.Witness F G u) (fun _ => DateRange.Witness F n)
abbrev Tapes (F : Type) [Zero F] (u n : ℕ) : Fin 2 → Type :=
  Fin.cases (BbsDate.Tape F u) (fun _ => DateRange.Tape F n)
abbrev Responses (F : Type) (u n : ℕ) : Fin 2 → Type :=
  Fin.cases (BbsDate.Scalars F u) (fun _ => DateRange.Masks F n)
abbrev Address (F G G₂ : Type) [Field F] [AddCommGroup G] [Module F G] [AddCommGroup G₂]
    [Module F G₂] (u n : ℕ) :=
  (BbsDate.Statement F G G₂ u × BbsDate.First G) ⊕ (DateRange.Statement F G n × DateRange.First G n)
abbrev Output (F G : Type) [Zero G] (u n : ℕ) := Nonzero G × BbsDate.Proof F G u × DateRange.Proof F G n

abbrev bbsHash (s : BbsDate.Statement F G G₂ u) (a : BbsDate.First G) : Address F G G₂ u n :=
  .inl (s, a)

abbrev dateHash (s : DateRange.Statement F G n) (a : DateRange.First G n) : Address F G G₂ u n :=
  .inr (s, a)

/-- The tagged inputs record the public statement and first message for the two roles. -/
abbrev hashIn (i : Fin 2) : Stmts F G G₂ u n i → Firsts G n i → Address F G G₂ u n :=
  Fin.cases (motive := fun i => Stmts F G G₂ u n i → Firsts G n i → Address F G G₂ u n)
    (fun s a => .inl (s, a)) (fun _ s a => .inr (s, a)) i

noncomputable def coreFS :
    CompactFS (BbsDate.Statement F G G₂ u) (BbsDate.Proof F G u) (BbsDate.First G) F where
  checks s π := by
    classical
    let (a, b, d, z, c) := π
    exact decide (BbsDate.Accepts s (BbsDate.recoverFirst s a b d c z) c z ∧
      ∃ x : F, x • s.bp₂ = s.pk ∧ b = x • a)
  firstMsg s π :=
    let (a, b, d, z, c) := π
    BbsDate.recoverFirst s a b d c z
  chal _ π := π.2.2.2.2

variable [DecidableEq G]

/-- The group-level setting with one BBS entry and one date-range entry. -/
noncomputable abbrev setting (P : Parameters F G G₂ u n) :
    StarSetting 2 (Stmts F G G₂ u n) (Proofs F G u n) (Firsts G n)
      (Address F G G₂ u n) F (Output F G u n) where
  fs := Fin.cases (motive := fun i => CompactFS (Stmts F G G₂ u n i) (Proofs F G u n i) (Firsts G n i) F)
    coreFS (fun _ => DateRange.compactFS)
  stmt := Fin.cases (motive := fun i => Output F G u n → Stmts F G G₂ u n i)
    (fun out => P.core.withCommitment out.1) (fun _ out => rangeStmt P out.1)
  proof := Fin.cases (motive := fun i => Output F G u n → Proofs F G u n i)
    (fun out => out.2.1) (fun _ out => out.2.2)
  hashIn := hashIn
  hashIn_inj i := by
    refine Fin.cases ?_ (fun _ => ?_) i
    · intro s c s' c' h
      exact Prod.mk.inj (Sum.inl.inj h)
    · intro s c s' c' h
      exact Prod.mk.inj (Sum.inr.inj h)
  ok _ := true

noncomputable def relAt (i : Fin 2) :
    Stmts F G G₂ u n i → Witnesses F G u n i → Bool :=
  Fin.cases (motive := fun i => Stmts F G G₂ u n i → Witnesses F G u n i → Bool)
    BbsDate.relatedCheck (fun _ => DateRange.relatedCheck) i

variable [SampleableType F] [SampleableType (Nonzero F)] [SampleableType (Nonzero G)]

noncomputable abbrev entryAt (i : Fin 2) :
    EntryProver (Stmts F G G₂ u n i) (Witnesses F G u n i) (Firsts G n i) (Tapes F u n i)
      F (Responses F u n i) (Proofs F G u n i) (relAt i) :=
  Fin.cases (motive := fun i => EntryProver (Stmts F G G₂ u n i) (Witnesses F G u n i) (Firsts G n i)
    (Tapes F u n i) F (Responses F u n i) (Proofs F G u n i) (relAt i))
    BbsDate.entry (fun _ => DateRange.entry) i

/-- The conditioned prover samples the shared accepted commitment and inverts it to recover the
same opening for both witnesses. The accepted-opening equivalence justifies this sampling order. -/
noncomputable abbrev honest (P : Parameters F G G₂ u n) : Honest (setting P) where
  Req := Unit
  Cred := Credential F G u n
  Opn := Nonzero G
  Pub := Nonzero G
  sampleOpn _ := $ᵗ Nonzero G
  pub _ _ p := p
  stmt := Fin.cases (motive := fun i => Nonzero G → Stmts F G G₂ u n i)
    P.core.withCommitment (fun _ => rangeStmt P)
  Wit := Witnesses F G u n
  wit := Fin.cases (motive := fun i => Credential F G u n → Nonzero G → Witnesses F G u n i)
    (fun cred p => cred.core.withOpening (opening P cred p))
    (fun _ cred p => ⟨cred.bits, opening P cred p⟩)
  rel i s w := relAt i s w = true
  prover i := (entryAt i).prove (hashIn i)
  assemble p proofs := (p, proofs 0, proofs 1)

end Socket.BbsDate.Profile
