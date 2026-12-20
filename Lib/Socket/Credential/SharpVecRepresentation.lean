-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SharpVecTypes

namespace Socket.Credential.SharpVec

open Star

variable {F G : Type} {L N D : ℕ} [Field F] [AddCommGroup G] [Module F G]

variable (s : Statement F G L N D)

def representation : Secrets F L N →ₗ[F] Image F G N D where
  toFun w :=
    let m := w.2.2.2.2.1
    (-w.1 • s.points.A + w.2.1 • s.points.D,
      w.2.2.1 • s.points.D - sum s.bases m + w.2.2.2.1 • s.bases.holderBase,
      m ∘ s.layout.rev, commits s.bases s.layout m w.2.2.2.2.2)
  map_add' u v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.fst_add, Prod.snd_add, neg_add, add_smul]
      abel
    · simp only [Prod.fst_add, Prod.snd_add, sum, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      abel
    · rfl
    · funext i
      simp only [Prod.fst_add, Prod.snd_add, commits, Pi.add_apply, add_smul]
      abel
  map_smul' t v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, ← mul_neg, mul_smul,
        smul_add, RingHom.id_apply]
    · simp only [Prod.smul_fst, Prod.smul_snd, sum, Pi.smul_apply, smul_eq_mul, mul_smul,
        smul_add, smul_sub, Finset.smul_sum, RingHom.id_apply]
    · rfl
    · funext i
      simp only [Prod.smul_fst, Prod.smul_snd, commits, Pi.smul_apply, smul_eq_mul,
        mul_smul, smul_add, RingHom.id_apply]

def target : Image F G N D :=
  (s.points.B, s.bases.constantPoint + s.points.blinded, s.disclosed, s.points.commitments)

def firstMessage (p : Proof F L N) : Image F G N D :=
  PS.reconstruct (representation s) (target s) p.challenge p.response

def compact [DecidableEq G] (_s : Statement F G L N D) :
    CompactFS (Statement F G L N D) (Proof F L N) (Image F G N D) F where
  checks z _ := decide (z.points.A ≠ 0 ∧ z.points.D ≠ 0)
  firstMsg z := firstMessage z
  chal _ p := p.challenge

def read (a b : Proof F L N) : Secrets F L N :=
  (a.challenge - b.challenge)⁻¹ • (a.response - b.response)

theorem represents (w : Secrets F L N) :
    representation s w = target s ↔
      -w.1 • s.points.A + w.2.1 • s.points.D = s.points.B ∧
      w.2.2.1 • s.points.D - sum s.bases w.2.2.2.2.1 +
        w.2.2.2.1 • s.bases.holderBase = s.bases.constantPoint + s.points.blinded ∧
      w.2.2.2.2.1 ∘ s.layout.rev = s.disclosed ∧
      commits s.bases s.layout w.2.2.2.2.1 w.2.2.2.2.2 = s.points.commitments := by
  simp only [representation, target, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk.injEq]

theorem pair_represents [DecidableEq G] (a b : Proof F L N)
    (h : (compact s).TranscriptPair s a b) :
    representation s (read a b) = target s :=
  PS.reconstruct_pair (representation s) (target s) h.2.2.2 h.2.2.1

theorem honest_first (w mask : Secrets F L N) (c : F)
    (ok : representation s w = target s) :
    firstMessage s (honestProof w mask c) = representation s mask :=
  PS.reconstruct_honest (representation s) (target s) w ok mask c

theorem honest_pair [DecidableEq G] (w mask : Secrets F L N) (c d : F)
    (ok : representation s w = target s) (nz : s.points.A ≠ 0 ∧ s.points.D ≠ 0)
    (hd : c ≠ d) :
    (compact s).TranscriptPair s (honestProof w mask c) (honestProof w mask d) := by
  refine ⟨decide_eq_true nz, decide_eq_true nz, ?_, hd⟩
  exact (honest_first s w mask c ok).trans (honest_first s w mask d ok).symm

end Socket.Credential.SharpVec
