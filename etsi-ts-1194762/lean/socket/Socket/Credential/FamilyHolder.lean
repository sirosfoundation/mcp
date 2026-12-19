-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.FamilyBlocks
import Socket.Credential.SharpVecAttribution

/-! A holder credential uses the first matching (subject, encoded vector)
pair, not merely the first issuance with matching attributes. -/

namespace Socket.Credential.Blocks
open Star

variable {F G Msg Out : Type} {L P : ℕ} {I : Scheme F L}
    [Field F] [AddCommGroup G] [Module F G]

variable {C R : Type} {X : Frame I G Msg Out P}
    (K : Core X C) (A : Family X R) (k : I.Key) (o : Out) (c : C) (r : R)

variable {Row H : Type} [DecidableEq H] [DecidableEq F] [DecidableEq Msg]
    (subject : Row → H) (raw : Row → Fin L → Msg)
    (log : List Row) (who : I.Auth → H)

theorem issuedForHolder (accepted : K.accepts k o) (auth : K.evidence o c)
    (plugins : A.evidence o r) (wired : X.Wired o) (unique : (X.indices o).Nodup)
    (logged : ∀ a ∈ log, X.admits (raw a))
    (link : ∀ M, X.admits M → X.Linked M o) :
    (∃ v a, X.Picked subject raw log who (K.read o c) v a ∧
      (∀ j ∈ X.disclosed o, raw a j.1 = j.2) ∧ X.JointWitness k o v (A.read o r)) ∨
    X.HolderFresh subject raw log who k (K.read o c) ∨
    X.HolderAliased subject raw log who o (K.read o c) ∨
    X.Alternative k o (K.read o c) (A.read o r) := by
  obtain ⟨bound,h⟩ := K.sound k o c accepted auth
  rcases X.vector_attribution subject raw log who k o _ _ logged link bound wired h
      (A.sound o r plugins) with ⟨v,a,picked,success⟩ | other
  · obtain ⟨_,disc,u,eq,_,vals,_,agree,_⟩ := success
    have same := Sum.inl.inj (picked.1.symm.trans eq)
    subst u
    rw [eq] at h
    have adm := logged a picked.2.2.1
    have joint := X.joint_of_aligned k o v _ bound wired unique h agree
      (by rw [vals,Frame.domains_iff_linked]; exact link _ adm)
    refine .inl ⟨v,a,picked,?_,joint⟩
    exact disc.1
  · exact .inr other

end Socket.Credential.Blocks
