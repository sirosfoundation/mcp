-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Pair
import Mathlib.Algebra.Module.LinearMap.Basic

/-! # A second algebraic credential core

Pointcheval and Sanders, Short Randomizable Signatures, §4.2 and §6.2
(https://opencryptology.org/2015/525.pdf). Additive notation, fixed
parameters, one message width and one signing domain per issuer key.
We use a nonzero rerandomizer and check the first point is nonzero.
The authentication test is public. No hardness theorem or concrete
curve implementation is assumed in the following algebra. -/

namespace Socket.Credential.PS

open Star

variable {F G H GT : Type} {L : ℕ}

abbrev Secret (F : Type) (L : ℕ) := F × (Fin L → F)
abbrev Public (H : Type) (L : ℕ) := H × (Fin L → H)
abbrev Signature (G : Type) := G × G

variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
  [AddCommGroup GT] [Module F GT]
  (e : G →ₗ[F] H →ₗ[F] GT) (g : H)

def publicKey (k : Secret F L) : Public H L := (k.1 • g,fun j => k.2 j • g)

def evalKey (k : Public H L) (m : Fin L → F) : H := k.1 + ∑ j, m j • k.2 j

def verify (k : Public H L) (m : Fin L → F) (σ : Signature G) : Prop :=
  σ.1 ≠ 0 ∧ e σ.1 (evalKey k m) = e σ.2 g

def linearValue (k : Secret F L) (m : Fin L → F) : F :=
  k.1 + ∑ j, m j * k.2 j

def sign (k : Secret F L) (m : Fin L → F) (h : G) : Signature G :=
  (h,linearValue k m • h)

theorem at_secret (k : Secret F L) (m : Fin L → F) :
    evalKey (publicKey g k) m = linearValue k m • g := by
  simp only [evalKey,publicKey,linearValue,add_smul,Finset.sum_smul,mul_smul]

theorem sign_correct (k : Secret F L) (m : Fin L → F) (h : G) (nonzero : h ≠ 0) :
    verify e g (publicKey g k) m (sign k m h) := by
  refine ⟨nonzero,?_⟩
  simp only [sign,at_secret,map_smul,LinearMap.smul_apply]

/-- Mask the signature as in the multi-message possession proof. -/
def blind (σ : Signature G) (r t : F) : Signature G :=
  (r • σ.1,r • (σ.2 + t • σ.1))

def unmask (s : Signature G) (t : F) : Signature G :=
  (s.1,s.2 - t • s.1)

theorem unmask_blind (σ : Signature G) (r t : F) :
    unmask (blind σ r t) t = (r • σ.1,r • σ.2) := by
  simp only [unmask,blind,smul_add,smul_comm r t,add_sub_cancel_right]

/-- The extra scalar is a proof witness. It need not appear in the signed vector. -/
def blindedEquation (k : Public H L) (m : Fin L → F) (s : Signature G) (t : F) : Prop :=
  e s.1 (evalKey k m) + t • e s.1 g = e s.2 g

theorem blind_correct {k : Public H L} {m : Fin L → F} {σ : Signature G}
    (valid : verify e g k m σ) {r : F} (hr : r ≠ 0) (t : F) :
    (blind σ r t).1 ≠ 0 ∧ blindedEquation e g k m (blind σ r t) t := by
  refine ⟨smul_ne_zero hr valid.1,?_⟩
  simp only [blindedEquation,blind,map_smul,map_add,LinearMap.smul_apply,LinearMap.add_apply,
    valid.2,smul_add,smul_comm r t]

theorem unmask_correct {k : Public H L} {m : Fin L → F} {s : Signature G} {t : F}
    (nz : s.1 ≠ 0) (eq : blindedEquation e g k m s t) :
    verify e g k m (unmask s t) := by
  refine ⟨nz,?_⟩
  simp only [unmask,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply]
  exact eq_sub_iff_add_eq.mpr eq

/-- Use a distinct signing key per domain. The presentation context
will be part of the proof statement. This algebra does not encode a
separate issuer header into the signature. -/
def scheme (L : ℕ) : Scheme F L where
  Key := Secret F L
  Public := Public H L
  Domain := Unit
  Auth := Signature G
  Failure := Empty
  pk := publicKey g
  domain _ := ()
  verifies k _ := verify e g (publicKey g k)
  failed _ _ _ := False

end Socket.Credential.PS
