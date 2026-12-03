-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Agm.Proofs.SigningKeyRecovery

/-! # The rejection branches of the Annex A scalar signing procedure

The context fixes a checked generator set, its arity, the header/domain and a
public key supplied as the matching multiple of BP2. The public compilation
rejects an invalid key and length before touching the scalar table. After a
signature reply it rejects a zero scalar or identity signature point. This
exactly models checking the zero numerator and denominator in CoreSign.
-/
namespace Agm.Bbs
open OracleComp OracleSpec ENNReal

variable {F G G2 Out : Type} [Field F] [AddCommGroup G] [Module F G] [DecidableEq F] [DecidableEq G]
variable [SampleableType F] [AddCommGroup G2] [Module F G2] [DecidableEq G2]

def checkedSignature (sig : Option (G × F)) : Option (G × F) := do
  let (A, e) ← sig
  if e = 0 ∨ A = 0 then none else some (A, e)

def checkedSignInterface (L : Nat) (W : G2) : QueryImpl (SignHashSpec F G) (OracleComp (SignHashSpec F G))
  | .inl n => (SignHashSpec F G).query (.inl n)
  | .inr (.inl a) => (SignHashSpec F G).query (.inr (.inl a))
  | .inr (.inr m) => if W = 0 ∨ m.length ≠ L then pure none else
    checkedSignature <$> (liftM ((SignHashSpec F G).query (.inr (.inr m))) : OracleComp (SignHashSpec F G) _)

noncomputable def coreSignTyped (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat) (m : List F) :
    StateT (ScalarTable F) ProbComp (Option (G × F)) := fun st => do
  if x = 0 ∨ m.length ≠ L then return (none, st)
  let (e, st') ← (readScalar (signingFields x ip.domain m)).run st
  let B := issuerB ip gv m
  pure (if e = 0 ∨ x + e = 0 ∨ B = 0 then none else some ((x + e)⁻¹ • B, e), st')

noncomputable def checkedShared (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat) :
    QueryImpl (SignHashSpec F G) (StateT (ScalarTable F) ProbComp)
  | .inl n => StateT.lift (liftM (unifSpec.query n))
  | .inr (.inl a) => readScalar a
  | .inr (.inr m) => coreSignTyped ip gv x L m

omit [SampleableType F] in
private theorem checkedSignature_eq (x e : F) (B : G) :
    checkedSignature (if x + e = 0 then none else some ((x + e)⁻¹ • B, e)) =
      (if e = 0 ∨ x + e = 0 ∨ B = 0 then none else some ((x + e)⁻¹ • B, e)) := by
  by_cases denom : x + e = 0
  · simp [denom, checkedSignature]
  · simp [denom, checkedSignature, inv_ne_zero denom]

private theorem checkedSign_step (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat)
    (base : G2) (hb : base ≠ 0) (t : (SignHashSpec F G).Domain) :
    simulateQ (sharedSignHash ip gv x) (checkedSignInterface L (x • base) t) = checkedShared ip gv x L t := by
  rcases t with n | (a | m)
  · simp [checkedSignInterface, checkedShared, sharedSignHash]
  · simp [checkedSignInterface, checkedShared, sharedSignHash]
  · apply StateT.ext
    intro st
    by_cases valid : x = 0 ∨ m.length ≠ L
    · simp [checkedSignInterface, checkedShared, coreSignTyped, StateT.run, hb, valid]
      rfl
    · simp only [checkedSignInterface, smul_eq_zero, hb, or_false, valid, ite_false, simulateQ_map,
        simulateQ_spec_query, sharedSignHash, StateT.run_map, checkedShared]
      cases he : st (signingFields x ip.domain m) <;>
        simp [coreSignTyped, readScalar, StateT.run, keyedSignImpl, valid, he, checkedSignature_eq]

/-- Equality of entire runs with arbitrary public/signing/coin interleaving,
including refusal replies and the exact ideal cache left by each execution. -/
theorem coreSignTyped_client (ip : IssuerParams F) (gv : Nat → G) (x : F) (L : Nat) (base : G2)
    (hb : base ≠ 0) (p : OracleComp (SignHashSpec F G) Out) (st : ScalarTable F) :
    (simulateQ (sharedSignHash ip gv x) (simulateQ (checkedSignInterface L (x • base)) p)).run st =
      (simulateQ (checkedShared ip gv x L) p).run st := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, checkedSign_step ip gv x L base hb]
    exact bind_congr (fun z => ih z.1 z.2)

noncomputable def coreSignTypedTrial (ip : IssuerParams F) (L n0 nh : Nat) (g : G) (base : G2)
    (client : G → (Fin (n0 + nh) → G) → G2 → OracleComp (SignHashSpec F G) Out) : ProbComp Out := do
  let y ← $ᵗ (Fin (n0 + nh) → F)
  let x ← $ᵗ F
  let points := fun i => y i • g
  let gen := genVal g fun i : Fin n0 => points (Fin.castAdd nh i)
  (simulateQ (checkedShared ip gen x L) (client g points (x • base))).run' (fun _ => none)

/-- The exact scalar CoreSign branches are enforced in the public shared-hash
game. Replacing the signing-hash slice by the cached AGM signer costs only
the existing issuer-key recovery bound for the compiled, guarded client. -/
theorem coreSignTypedTrial_keyRecovery (ip : IssuerParams F) (L n0 nh : Nat) (g : G) (base : G2)
    (hb : base ≠ 0) (client : G → (Fin (n0 + nh) → G) → G2 → OracleComp (SignHashSpec F G) Out)
    (win : Out → Prop) :
    let filtered := fun g points W => simulateQ (checkedSignInterface L W) (client g points W)
    Pr{let o ← (coreSignTypedTrial ip L n0 nh g base client)}[win o] ≤
      Pr{let o ← (publicHashSigningTrial ip false n0 nh g base filtered)}[win o] +
      Pr{let b ← (keyRecExperiment ip n0 nh g base (signingHashKeyRecovery base filtered))}[b = true] := by
  intro filtered
  have eq : publicHashSigningTrial ip true n0 nh g base filtered = coreSignTypedTrial ip L n0 nh g base client := by
    unfold coreSignTypedTrial publicHashSigningTrial
    simp only [ite_true, StateT.run'_eq, filtered, coreSignTyped_client _ _ _ _ _ hb]
  rw [← eq]
  exact publicHashSigningTrial_keyRecovery ip n0 nh g base hb filtered win

end Agm.Bbs
