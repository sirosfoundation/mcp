-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedStatisticalSetup
import Socket.Credential.PublicCommitmentSimulation
import Socket.Credential.TypedLinkGame

/-! # Changing the way simulated commitments are sampled

The honest public setup, prover, statement, verifier and security
game stay unchanged. The new simulator samples its public setup
before any statement, then uses that setup, statement and issuer
public key to prepare the simulated commitments. This interface
has no issuer secret, witness or hidden setup state. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.PublicSampler

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Issue
attribute [local instance] Description.msgEq Point.msgEq
variable (d : Description)
abbrev Law := Composite.Front d.U (Stmt d) d.PK d.G d.N
variable (g : Law d) (z : Stmt d) (pk : d.PK) (w : Visible.Witness d)

local notation "sys" => system d.c d.verify d.phi d.core d.plugins
local notation "inst" => links d.c d.verify d.phi d.core d.plugins
local notation "orig" => (Typed.attach d.c d.verify d.phi d.core d.plugins z w)
local notation "ok" => (d.task.relation () (z,pk) w)
local notation "assembled" => Composite.assemble sys d.c inst d.dummy g

def protocol : SystemProof d.task :=
  { d.protocol with
    simulated := (assembled).simulated
    simulate := (assembled).simulate }

theorem unchanged :
    (protocol d g).honest () (z,pk) w =
      d.protocol.honest () (z,pk) w := rfl

noncomputable def fee : ℝ≥0∞ :=
  distance (d.c.shownVector (w.1 ∘ z.committed)) (g.output z pk)

theorem lower :
    fee d g z pk w ≤
      distance (d.protocol.honest () (z,pk) w) ((protocol d g).fake () (z,pk)) := by
  unfold Description.protocol
  rw [honest_eq]
  exact Composite.frontLower sys d.c inst d.dummy z pk orig.2 g

theorem upper (valid : ok)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    distance (d.protocol.honest () (z,pk) w) ((protocol d g).fake () (z,pk)) ≤
      (∑ i, δ i) + fee d g z pk w := by
  unfold Description.protocol
  rw [honest_eq]
  exact Composite.frontUpper sys d.c inst d.dummy z pk orig.2 g valid δ loc

def Close (η : ℝ≥0∞) := ∀ z pk w, d.task.relation () (z,pk) w → fee d g z pk w ≤ η

theorem required (η : ℝ≥0∞) (priv : (protocol d g).Private η) : Close d g η :=
  fun x key v h => (lower d g x key v).trans (priv () (x,key) v h)

theorem sufficient (η : ℝ≥0∞) (hide : Close d g η)
    (δ : d.point.Index → ℝ≥0∞)
    (loc : ∀ i, (d.point.methods i).proof.Private (δ i)) :
    (protocol d g).Private ((∑ i, δ i) + η) := by
  rintro ⟨⟩ ⟨x,key⟩ v good
  exact (upper d g x key v good δ loc).trans (add_le_add le_rfl (hide x key v good))

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.PublicSampler
