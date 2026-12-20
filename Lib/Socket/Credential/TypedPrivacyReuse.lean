-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.TypedPrivacyTransfer

/-! # Reusing the original composite privacy theorem

The request and auxiliary witnesses identify all predicate inputs.
An earlier credential may use a different issuer, authenticator and
hidden values outside the committed positions. Only existence of
a comparison record is needed. No one computes it in the simulator. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Transfer

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local instance] Description.msgEq
open Issue
variable (d : Description)

def original : PublicSampler.Law d where
  setup := d.c.setup
  generate u _ _ := (d.c.withDummy d.dummy).zeros d.N u

theorem ordinary (ε : ℝ≥0∞) :
    (PublicSampler.protocol d (original d)).Private ε ↔ d.protocol.Private ε := by
  have E (z : Stmt d) (pk : d.PK) :
      (PublicSampler.protocol d (original d)).fake () (z,pk) = d.protocol.fake () (z,pk) := by
    unfold Description.protocol
    rw [simulated_eq]
    rfl
  constructor <;> intro H <;> rintro ⟨⟩ ⟨z,pk⟩ w ok
  · rw [← E z pk]
    exact H () (z,pk) w ok
  · rw [E z pk]
    exact H () (z,pk) w ok

theorem fixed (x : Stmt d) (m n : Values d) (a : Auxiliaries d)
    (same : ∀ j, m (x.committed j) = n (x.committed j)) :
    law d x m a = law d x n a := by
  have H (u : d.U) (r : Tape d) : commitments d x m u r = commitments d x n u r :=
    congrArg (fun t => d.c.vector u t r) (show m ∘ x.committed = n ∘ x.committed from funext same)
  have V (r : Tape d) (j : Fin d.P) : evidence d x m a r j = evidence d x n a r j :=
    Prod.ext (funext fun l => Prod.ext (same (x.pick j l)) rfl) rfl
  have A : honest d x m a = honest d x n a := by
    funext u p r j
    rw [honest,honest,V]
  simp only [law,H,A]

variable (k : Core d)
local notation "new" => (install d k)
local notation "headLaw" => coreSystem d.c k.verify k.prove

def Covered : Prop := ∀ x key y, (new).task.relation () (x,key) y →
    ∃ old rec sig, d.verify old rec sig ∧
      (∀ a ∈ x.disclosed, rec a.1 = a.2) ∧ (∀ j, rec (x.committed j) = y.1 (x.committed j))

theorem reusable (x : Stmt d) (key : k.PK) (y : Visible.Witness new)
    (valid : (new).task.relation () (x,key) y)
    (old : d.PK) (m : Values d) (sig : d.A)
    (auth : d.verify old m sig)
    (revealed : ∀ a ∈ x.disclosed, m a.1 = a.2)
    (same : ∀ j, m (x.committed j) = y.1 (x.committed j)) :
    d.task.relation () (x,old) (m,sig,y.2.2) := by
  refine ⟨auth,revealed,?_⟩
  intro j
  have E : m ∘ x.committed ∘ x.pick j = y.1 ∘ x.committed ∘ x.pick j :=
    funext fun l => same (x.pick j l)
  exact E.symm ▸ valid.2.2 j

theorem byCoverage (δ ε : ℝ≥0∞) (safe : (headLaw).proof.Private δ)
    (earlier : d.protocol.Private ε) (cover : Covered d k) :
    (new).protocol.Private (δ + ε) := by
  apply (ordinary new _).mp
  have E := inheritAll d (original d) k (original new) δ ε 0 0 safe ((ordinary d ε).mpr earlier) (by
    intro x key y ok
    obtain ⟨old,m,sig,auth,revealed,same⟩ := cover x key y ok
    refine ⟨old,(m,sig,y.2.2),reusable d k x key y ok old m sig auth revealed same,
      ?_,(distance_self _).le⟩
    change distance (law d x y.1 y.2.2) (law d x m y.2.2) ≤ 0
    rw [fixed d x m y.1 y.2.2 same,distance_self])
  simpa only [zero_add,add_zero] using E

theorem bySigning (δ ε : ℝ≥0∞) (safe : (headLaw).proof.Private δ)
    (earlier : d.protocol.Private ε)
    (covers : ∀ key v a, k.verify key v a → ∃ old sig, d.verify old v sig) :
    (new).protocol.Private (δ + ε) := by
  refine byCoverage d k δ ε safe earlier ?_
  intro x key y valid
  obtain ⟨old,sig,auth⟩ := covers key y.1 y.2.1 valid.1
  exact ⟨old,y.1,sig,auth,valid.2.1,fun _ => rfl⟩

/-- If the commitments hide perfectly one only has to match signed
values read by a predicate, in addition to the public disclosures. -/
theorem bySelected (δ ε : ℝ≥0∞) (safe : (headLaw).proof.Private δ)
    (earlier : d.protocol.Private ε) (hide : d.c.PublicHiding)
    (cover : ∀ x key y, (new).task.relation () (x,key) y →
      ∃ old m sig, d.task.relation () (x,old) (m,sig,y.2.2) ∧
        ∀ j l, m (x.committed (x.pick j l)) = y.1 (x.committed (x.pick j l))) :
    (new).protocol.Private (δ + ε) := by
  apply (ordinary new _).mp
  have E := inheritAll d (original d) k (original new) δ ε 0 0 safe ((ordinary d ε).mpr earlier) (by
    intro x key y ok
    obtain ⟨old,m,sig,prior,same⟩ := cover x key y ok
    refine ⟨old,(m,sig,y.2.2),prior,?_,(distance_self _).le⟩
    let : MeasurableSpace (Projection d) := ⊤
    have H := sameSelected d x m y.2.2 y.1 k old sig key y.2.1 hide same
    have G := (baseLaw d x m y.2.2 old sig).symm.trans
      (H.trans (nextLaw d x y.1 y.2.2 k key y.2.1))
    exact (measureETVDist_eq_zero_iff _ _).mpr G.symm.evalDist_eq |>.le)
  simpa only [zero_add,add_zero] using E

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Typed.Exchange.Shared.Transfer
