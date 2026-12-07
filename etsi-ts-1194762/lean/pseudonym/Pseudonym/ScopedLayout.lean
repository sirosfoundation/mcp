-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Pseudonym.SocketInstantiation

/-!
The fixed layout has the BBS proof at slot 0 and the pseudonym proof at
slot 1, corresponding to plugin entry 0 in a one-plugin request. Its one
typed oracle takes the BBS statement and first message on the left and the
canonical PM challenge fields on the right.
These are typed inputs. Matching an octet verifier requires its serialization
and domain separation to realize this model, and PM-7/EV-2 still governs the
collision alternative for the envelope digest.
-/

namespace Pseudonym

open Socket Star OracleComp OracleSpec ENNReal

/-- The dependent family for the two entries of the fixed layout. -/
abbrev BbsPseudonymFamily (B PM : Type) : Fin 2 → Type :=
  WithPseudonym (n := 0) B PM (fun _ => Empty)

/-- One oracle with disjoint typed BBS and PM challenge inputs. -/
abbrev BbsPseudonymHashIn (StB CmB G : Type) (k : ℕ) (Nonce : Type) : Type :=
  (StB × CmB) ⊕ ChallengeFields G k Nonce

private def bbsPmCases {motive : Fin 2 → Sort _} (bbs : motive 0) (pm : motive (pmIndex 0)) :
    (i : Fin 2) → motive i :=
  Fin.cases bbs (Fin.cases pm (fun i => i.elim0))

private theorem bbs_of_ne_pm (i : Fin 2) (hi : i ≠ pmIndex 0) : i = 0 :=
  bbsPmCases (motive := fun i => i ≠ pmIndex 0 → i = 0) (fun _ => rfl)
    (fun h => (h rfl).elim) i hi

variable {F G : Type} {k : ℕ} {Nonce StB PfB CmB Out : Type} {scope : ScopeConfig F G}

/-- The BBS verifier, the two decoded proofs and statements, and the remaining
    presentation checks. The PM verifier itself is fixed by the layout. -/
structure BbsPseudonymData (StB PfB CmB : Type) (scope : ScopeConfig F G)
    (k : ℕ) (Nonce Out : Type) where
  fsB : CompactFS StB PfB CmB F
  stmtB : Out → StB
  proofB : Out → PfB
  stmtPM : Out → {s : ScopedStatement F G k Nonce scope // s.index = 0}
  proofPM : Out → Proof F k
  ok : Out → Bool

private def bbsPmHashIn : (i : Fin 2) →
    BbsPseudonymFamily StB (ScopedStatement F G k Nonce scope) i →
    BbsPseudonymFamily CmB (First G k) i → BbsPseudonymHashIn StB CmB G k Nonce :=
  bbsPmCases (fun s a => .inl (s, a)) (fun s a => .inr (s.challengeFields a))

variable [Field F] [AddCommGroup G] [Module F G]

/-- The fixed BBS and pseudonym setting. Each typed hash input determines its
    own statement and first message by construction. -/
noncomputable def bbsPseudonymSetting (pg : PedGens G)
    (A : BbsPseudonymData StB PfB CmB scope k Nonce Out) :
    StarSetting 2 (BbsPseudonymFamily StB (ScopedStatement F G k Nonce scope))
      (BbsPseudonymFamily PfB (Proof F k)) (BbsPseudonymFamily CmB (First G k))
      (BbsPseudonymHashIn StB CmB G k Nonce) F Out where
  fs := bbsPmCases A.fsB (scopedFS pg)
  stmt := bbsPmCases A.stmtB (fun o => (A.stmtPM o).val)
  proof := bbsPmCases A.proofB A.proofPM
  hashIn := bbsPmHashIn
  hashIn_inj := by
    refine bbsPmCases ?_ ?_
    · intro s a s' a' h
      exact Prod.mk.inj (Sum.inl.inj h)
    · intro s a s' a' h
      have he : s.challengeFields a = s'.challengeFields a' := Sum.inr.inj h
      have hp : (s, a) = (s', a') := ScopedStatement.challengeFields_injective he
      exact Prod.mk.inj hp
  ok := A.ok

variable (pg : PedGens G) (A : BbsPseudonymData StB PfB CmB scope k Nonce Out)

@[simp]
theorem bbsPseudonymSetting_hashIn_bbs (s : StB) (a : CmB) :
    (bbsPseudonymSetting pg A).hashIn 0 s a = .inl (s, a) := rfl

@[simp]
theorem bbsPseudonymSetting_hashIn_pm (s : ScopedStatement F G k Nonce scope) (a : First G k) :
    (bbsPseudonymSetting pg A).hashIn (pmIndex 0) s a = .inr (s.challengeFields a) := rfl

/-- Proof slot one carries plugin entry zero of the one-plugin request. -/
theorem bbsPseudonymSetting_entryIndex (o : Out) :
    ((bbsPseudonymSetting pg A).stmt (pmIndex 0) o).index = 0 :=
  (A.stmtPM o).property

/-- The BBS and PM entries are separated even when taken from different outputs. -/
theorem bbsPseudonymHashOf_ne (o o' : Out) :
    (bbsPseudonymSetting pg A).hashOf 0 o ≠ (bbsPseudonymSetting pg A).hashOf (pmIndex 0) o' :=
  Sum.inl_ne_inr

/-- The explicit two-entry setting has hash-input multiplicity one, across all outputs. -/
theorem bbsPseudonymHashMultOne : HashMult (bbsPseudonymSetting pg A) 1 := by
  let tag : BbsPseudonymHashIn StB CmB G k Nonce → Bool := fun x =>
    match x with
    | .inl _ => false
    | .inr _ => true
  refine pmHashMultOne (S := bbsPseudonymSetting pg A) tag true Sum.inr
    (bbsPseudonymSetting_hashIn_pm pg A) (fun _ => rfl) ?_ ?_
  · intro i hi o
    rw [bbs_of_ne_pm i hi]
    change false ≠ true
    decide
  · intro i j hi hj _ _ _
    exact (bbs_of_ne_pm i hi).trans (bbs_of_ne_pm j hj).symm

variable {L : ℕ} {I : Issuer F G L}
variable [DecidableEq F] [Fintype F] [Inhabited F] [SampleableType F]
variable [DecidableEq (BbsPseudonymHashIn StB CmB G k Nonce)]

/-- Joint extraction for the fixed layout, with the signed-nym conclusion on
    the signature branch. The layout determines multiplicity one. -/
theorem bbsPseudonymS2SignedNym (X : PairSocket F G L 1 (bbsPseudonymSetting pg A) I)
    (h : PairMatch X) (W : EncodedWiring X) (ell : ℕ) (hell : 1 ≤ ell)
    (hslot : (X.slot 0).Bound ∧ (X.slot 0).ell ≤ ell)
    (hcore : X.CoreSound) (hwired : X.Wired) (key : I.K)
    (Pv : OracleComp (ProverSpec (BbsPseudonymHashIn StB CmB G k Nonce) F) Out) (q : ℕ)
    (hq : IsQueryBoundP Pv (· matches .inr _) q) :
    letI : UniformAnswerMeasure ((Unit →ₒ F) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
    Pr{let b ← starVerifyRun (bbsPseudonymSetting pg A) Pv}[b = true] -
      ((q + 2) * ell : ℝ≥0∞) / Fintype.card F ≤
    Pr{let r ← socketExtractor (bbsPseudonymSetting pg A) (fun i => (X.slot i).compat) Pv q}[
      ∃ o π₂, r.1 = some (o, π₂) ∧ (bbsPseudonymSetting pg A).ok o = true ∧
      (X.pkOf ((bbsPseudonymSetting pg A).stmt 0 o) = I.pk key →
        X.JointConclusion key o π₂ ∧ SignedNym X W o π₂)] := by
  have hotherSlot : ∀ i, i ≠ pmIndex 0 → (X.slot i).Bound ∧ (X.slot i).ell ≤ ell := by
    intro i hi
    rw [bbs_of_ne_pm i hi]
    exact hslot
  have hotherSound : ∀ p : Fin 1, p ≠ 0 →
      PairSound ((bbsPseudonymSetting pg A).fs p.succ) (X.slot p.succ) (X.meaning p) X.pg (X.ext p) := by
    intro p hp
    exact (hp (Subsingleton.elim p 0)).elim
  have hs := pmS2SignedNym X h W 1 ell hell hotherSlot hotherSound
    (bbsPseudonymHashMultOne pg A) hcore hwired key Pv q
  -- The two query predicates both select the random oracle summand.
  specialize hs (by
    convert hq using 1
    funext i
    cases i <;> rfl)
  simpa [one_add_one_eq_two] using hs

end Pseudonym
