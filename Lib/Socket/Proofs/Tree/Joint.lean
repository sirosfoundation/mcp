-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Proofs.Joint
import Socket.Statements.S2TreeJoint

/-!
# P3.1 (J_T) The joint meaning for a mixed layout

`jointTree : jointTreeStatement X`. As (J) (`Socket/Proofs/Joint.lean`), with each plugin's result
from its slot's soundness (`LayoutProof.sound_holds`: `PairSound` on a compatible pair, `TreeSound`
on a transcript tree):
* the core's result holds (`CoreSound`);
* each plugin's result holds: a failure event, or openings of its commitments with its relation
  when the issuance predicate holds;
* by the wiring, each plugin opening and the core's opening at the same position open one
  commitment: an explicit Pedersen relation, or the plugin's openings are the core's.
-/

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]
variable {M : ℕ} {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}

/-- A plugin's result holds for an output and right witnesses, by its slot's soundness. -/
theorem LayoutProof.sound_holds (S : StarSetting M Stmt Proof Commit H Chal Out)
    (pg : PedGens G) : ∀ (lp : LayoutProof M Chal Out) (Mn : Meaning F G (lp.StmtT S))
    (ext : lp.Ext S Mn) (o : Out) (w : lp.Wit S), lp.Sound S pg Mn ext → lp.Good S o w →
      Mn.Holds pg (lp.stmtAt S o) (lp.extAt S Mn ext o w)
  | .pair i _, _, _, o, w, hs, hg => hs (S.stmt i o) (S.proof i o) w hg
  | .tree _ _ _ _ _ _ _ stmtOf _, _, _, o, _, hs, hg => hs (stmtOf o) _ hg.1

variable {L P : ℕ} {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}

/-- **(J_T) The joint meaning for a mixed layout.** -/
theorem jointTree (X : LayoutSocket F G L P S I) : jointTreeStatement X := by
  intro hcore hplug hwired k o π₂ w hok hpk hcp hgood
  have hc := hcore k (S.stmt X.core o) (S.proof X.core o) π₂ hpk hcp
  refine ⟨hc, fun m A e opsC hsig p => ?_⟩
  have hp := LayoutProof.sound_holds S X.pg (X.plug p) (X.meaning p) (X.ext p) o (w p)
    (hplug p) (hgood p)
  obtain ⟨hws, hcom⟩ := hwired o hok p
  change X.coreExt (S.stmt X.core o) (S.proof X.core o) π₂ = _ at hsig
  rw [hsig] at hc
  obtain ⟨hC, -, -, -⟩ := hc
  unfold LayoutSocket.plugRes
  revert hp
  cases (X.plug p).extAt S (X.meaning p) (X.ext p) o (w p) with
  | inr b => exact id
  | inl r =>
    obtain ⟨ops, wt⟩ := r
    rintro ⟨hops, hrel⟩
    rw [hcom] at hops
    have hL := forall₂_wire hC hws
    by_cases hdiff : ∃ a c, (a, c) ∈ ops.zip ((X.wire p o).map fun b => opsC.getD b (0, 0)) ∧
        a ≠ c
    · left
      obtain ⟨a, c, hmem, hne⟩ := hdiff
      obtain ⟨d, had, hcd⟩ := zip_opens_same hops hL a c hmem
      exact ⟨a, c, hmem, pedRel_of_opens had hcd hne⟩
    · right
      push Not at hdiff
      have heq : ops = (X.wire p o).map fun b => opsC.getD b (0, 0) :=
        eq_of_zip_eq (hops.length_eq.symm.trans hL.length_eq) hdiff
      refine ⟨?_, fun hiss => hrel hiss⟩
      rw [heq, List.map_map]
      rfl

end Socket
