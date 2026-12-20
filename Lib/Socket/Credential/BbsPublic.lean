-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Bbs
import Socket.Credential.PublicWitness
import Mathlib.Algebra.Module.LinearMap.Basic

/-! # Public pairing equation for the BBS adapter

The credential relation is the algebraic one used in the socket game.
It allows a zero response scalar e. The statement says nothing about
the acceptance rules of an octet decoder. -/

namespace Socket.Credential.Bbs
open Star

variable {F G G₂ GT : Type} {L : ℕ} [Field F]
  [AddCommGroup G] [Module F G] [AddCommGroup G₂] [Module F G₂]
  [AddCommGroup GT] [Module F GT]
  (pair : G →ₗ[F] G₂ →ₗ[F] GT) (base : G₂)

/-- Check the signature using the public issuer point. -/
def publicEquation (sg : SigGens G L) (W : G₂) (d : F)
    (m : Fin L → F) (a : G × F) : Prop :=
  a.1 ≠ 0 ∧ pair a.1 (W + a.2 • base) = pair (Bm sg d m) base

/-- This direction uses bilinearity alone. -/
theorem publicEquation_of_sigEq {sg : SigGens G L} {W : G₂} {x d : F}
    {m : Fin L → F} {a : G × F} (key : W = x • base)
    (h : SigEq sg d x m a.1 a.2) : publicEquation pair base sg W d m a := by
  refine ⟨h.1, ?_⟩
  rw [key, ← add_smul, ← h.2, map_smul, map_smul, LinearMap.smul_apply]

/-- The converse uses nondegeneracy at the registered base. -/
theorem publicEquation_iff_sigEq {sg : SigGens G L} {W : G₂} {x d : F}
    {m : Fin L → F} {a : G × F} (key : W = x • base)
    (nd : ∀ D, pair D base = 0 → D = 0) :
    publicEquation pair base sg W d m a ↔ SigEq sg d x m a.1 a.2 := by
  refine ⟨fun h => ⟨h.1, ?_⟩, publicEquation_of_sigEq pair base key⟩
  apply sub_eq_zero.mp
  apply nd
  have eq := h.2
  rw [key, ← add_smul, map_smul] at eq
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, eq, sub_self]

variable {Msg H Chal Out : Type} {P : ℕ}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : PairSocket F G L P S I) (enc : Msg → F) (admitRaw : (Fin L → Msg) → Prop)
  (disclosed : Out → List (Fin L × Msg)) (point : I.PK → G₂)
  (Φ : (p : Fin P) → Stmt p.succ → List F → (X.meaning p).Wit → Prop)

local notation "Y" => adapter X enc admitRaw disclosed

def publicRelation : (Y).frame.PublicRelation where
  verify pk := publicEquation (F := F) pair base X.sg (point pk)
  predicate := Φ

/-- The public credential premise in Frame.publicComposition is discharged
by the registered key equation. Each plugin supplies its own predicate
implication on the ordered values in its issuer domain. -/
theorem publicImplements (k : I.K) (key : point (I.pk k) = I.sk k • base)
    (localProof : ∀ p s ops w, (X.meaning p).iss s (ops.map Prod.fst) →
      (X.meaning p).rel s ops w → Φ p s (ops.map Prod.fst) w) :
    (Y).frame.Implements
      (publicRelation pair base X enc admitRaw disclosed point Φ) k := by
  refine ⟨?_, localProof⟩
  intro m a h
  exact publicEquation_of_sigEq pair base (a := a) key h

end Socket.Credential.Bbs
