-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PSSignature

/-! # One representation for the PS signature, disclosures and openings

Adapt the signature possession equation of Pointcheval and Sanders
§6.2. The same response coordinate for each signed message occurs in
the pairing equation, every matching disclosure and every matching
Pedersen equation. The commitment and disclosure positions belong
to the statement. The layout check can impose further restrictions.
The number of committed positions is N and that of disclosures is D. -/

namespace Socket.Credential.PS

open Star

variable {F G H GT Context : Type} {L N D : ℕ}

structure Statement (F G H Context : Type) (L N D : ℕ) where
  pk : Public H L
  context : Context
  pos : Fin N → Fin L
  commitments : Fin N → G
  revealed : Fin D → Fin L
  values : Fin D → F

abbrev Secrets (F : Type) (L N : ℕ) := (Fin L → F) × F × (Fin N → F)
abbrev Image (F G GT : Type) (N D : ℕ) := GT × (Fin D → F) × (Fin N → G)

variable [Field F] [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
  [AddCommGroup GT] [Module F GT]
  (e : G →ₗ[F] H →ₗ[F] GT) (g : H) (pg : PedGens G)
  (x : Statement F G H Context L N D)

def commitments (pos : Fin N → Fin L) (m : Fin L → F) (r : Fin N → F) : Fin N → G :=
  fun i => m (pos i) • pg.Y0 + r i • pg.Y1

def rep (u : G) : Secrets F L N →ₗ[F] Image F G GT N D where
  toFun w := (e u (∑ j, w.1 j • x.pk.2 j) + w.2.1 • e u g,
    w.1 ∘ x.revealed,commitments pg x.pos w.1 w.2.2)
  map_add' a b := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,Finset.sum_add_distrib,map_add]
      exact add_add_add_comm _ _ _ _
    · rfl
    · funext i
      simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply,commitments,add_smul]
      exact add_add_add_comm _ _ _ _
  map_smul' t a := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_smul,
        ← Finset.smul_sum,map_smul,smul_add,RingHom.id_apply]
    · rfl
    · funext i
      simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,commitments,smul_eq_mul,
        mul_smul,smul_add,RingHom.id_apply]

def target (s : Signature G) : Image F G GT N D :=
  (e s.2 g - e s.1 x.pk.1,x.values,x.commitments)

theorem represents (s : Signature G) (w : Secrets F L N) :
    rep e g pg x s.1 w = target e g x s ↔
      blindedEquation e g x.pk w.1 s w.2.1 ∧ w.1 ∘ x.revealed = x.values ∧
        commitments pg x.pos w.1 w.2.2 = x.commitments := by
  simp only [rep,LinearMap.coe_mk,AddHom.coe_mk,target,Prod.mk.injEq,blindedEquation,
    evalKey,map_add,add_assoc]
  rw [eq_sub_iff_add_eq,add_comm _ (e s.1 x.pk.1)]

/-- Masks, the true message vector, one signature blinder and one
opening per committed position. No secret is needed for recomputation. -/
def reconstruct {W V : Type} [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] (f : W →ₗ[F] V) (b : V) (a : F) (z : W) :=
  f z - a • b

theorem reconstruct_honest {W V : Type} [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] (f : W →ₗ[F] V) (b : V) (w : W) (ok : f w = b)
    (mask : W) (a : F) : reconstruct f b a (mask + a • w) = f mask := by
  rw [reconstruct,map_add,map_smul,ok,add_sub_cancel_right]

theorem reconstruct_pair {W V : Type} [AddCommGroup W] [Module F W]
    [AddCommGroup V] [Module F V] (f : W →ₗ[F] V) (b : V) {a a' : F} {z z' : W}
    (different : a ≠ a') (common : reconstruct f b a z = reconstruct f b a' z') :
    f ((a - a')⁻¹ • (z - z')) = b := by
  have E : f z - f z' = (a - a') • b := by
    rw [sub_smul]
    unfold reconstruct at common
    calc
      f z - f z' = (f z - a • b) - (f z' - a' • b) + (a • b - a' • b) := by abel
      _ = _ := by rw [common,sub_self,zero_add]
  rw [map_smul,map_sub,E,inv_smul_smul₀ (sub_ne_zero.mpr different)]

end Socket.Credential.PS
