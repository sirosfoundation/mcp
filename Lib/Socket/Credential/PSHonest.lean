-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PSSound

/-! # Honest PS presentations, including arbitrary fixed challenge replies

The proof follows §6.2 of Short Randomizable Signatures with additional
representation equations for the openings and literal disclosures.
It starts with an issued signature, a nonzero signature rerandomizer
and the given opening coins. Nothing here imposes a distribution on
the responder, randomizer, mask or challenge function. -/

namespace Socket.Credential.PS

open Star

variable {F G H GT Context : Type} {L N D : ℕ}
    [Field F] [AddCommGroup G] [Module F G] [AddCommGroup H] [Module F H]
    [AddCommGroup GT] [Module F GT] [DecidableEq G]
    (e : G →ₗ[F] H →ₗ[F] GT) (g : H) (pg : PedGens G)
    (x : Statement F G H Context L N D)

structure Admitted (σ : Signature G) (m : Fin L → F) (opening : Fin N → F) : Prop where
  valid : verify e g x.pk m σ
  disclosed : m ∘ x.revealed = x.values
  committed : commitments pg x.pos m opening = x.commitments

def announcement (points : Signature G) (mask : Secrets F L N) : First F G GT N D :=
  (points,rep e g pg x points.1 mask)

def respond (points : Signature G) (mask w : Secrets F L N) (challenge : F) :
    Proof F G L N :=
  ⟨points,challenge,mask + challenge • w⟩

def issueStatement (k : Secret F L) (context : Context) (pos : Fin N → Fin L)
    (rev : Fin D → Fin L) (m : Fin L → F) (opening : Fin N → F) : Statement F G H Context L N D :=
  ⟨publicKey g k,context,pos,commitments pg pos m opening,rev,m ∘ rev⟩

omit [DecidableEq G] in
theorem issued (k : Secret F L) (context : Context) (pos : Fin N → Fin L)
    (rev : Fin D → Fin L) (m : Fin L → F) (opening : Fin N → F) (h : G) (nz : h ≠ 0) :
    Admitted e g pg (issueStatement g pg k context pos rev m opening)
      (sign k m h) m opening :=
  ⟨sign_correct e g k m h nz,rfl,rfl⟩

variable {σ : Signature G} {m : Fin L → F} {opening : Fin N → F} {r : F}
    (t : F) (mask : Secrets F L N)

theorem agreed_first (ok : Admitted e g pg x σ m opening) (nr : r ≠ 0) (a : F) :
    (fs e g pg).firstMsg x (respond (blind σ r t) mask (m,t,opening) a) =
      announcement e g pg x (blind σ r t) mask := by
  have B := blind_correct e g ok.valid nr t
  have E := (represents e g pg x (blind σ r t) (m,t,opening)).mpr
    ⟨B.2,ok.disclosed,ok.committed⟩
  exact Prod.ext rfl (reconstruct_honest _ _ _ E mask a)

def present (σ : Signature G) (m : Fin L → F) (opening : Fin N → F)
    (r t : F) (mask : Secrets F L N) (oracle : First F G GT N D → F) : Proof F G L N :=
  respond (blind σ r t) mask (m,t,opening)
    (oracle (announcement e g pg x (blind σ r t) mask))

theorem complete [DecidableEq F] (ok : Admitted e g pg x σ m opening) (nr : r ≠ 0)
    (oracle : First F G GT N D → F) :
    let a := present e g pg x σ m opening r t mask oracle
    (fs e g pg).accepts x a (oracle ((fs e g pg).firstMsg x a)) = true := by
  have nz := (blind_correct e g ok.valid nr t).1
  dsimp only [present]
  rw [agreed_first e g pg x t mask ok nr]
  simp [Star.CompactFS.accepts,fs,respond,nz]

omit [AddCommGroup G] [Module F G] [DecidableEq G] in
theorem same_mask (points : Signature G) (w : Secrets F L N)
    (a b : F) (h : a ≠ b) :
    read (respond points mask w a) (respond points mask w b) = w := by
  simp only [read,respond,add_sub_add_left_eq_sub,← sub_smul,inv_smul_smul₀ (sub_ne_zero.mpr h)]

end Socket.Credential.PS
