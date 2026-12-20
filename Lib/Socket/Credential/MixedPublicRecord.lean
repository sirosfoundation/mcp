-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.MixedTreeLoss
import Socket.Credential.PublicRecovery

/-! # One actual witness on the retained mixed presentation

The scorer checks a specific successful record. The map assembling the
public witness only reads the extractor return. Authentication is on the
record's vector and need not equal the original signing reply. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Mixed
open Star

variable {F G Msg H Chal Out : Type} {L P M : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin M → Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out}
variable {Nonce R₁ R₂ T : Type}
variable (X : Mixed (P := P) I G Msg S) (J : FreshSigner I R₁ R₂ T)

local notation "Base" => I.Key × List (Fin L → Msg) × Nonce × Out × (Fin M → Chal)
local notation "Full" => (Base) × X.Ext
variable [Field F] [AddCommGroup G] [Module F G] (R : X.frame.PublicRelation)

def Certified (binds : ∀ i, Stmt i → Nonce → Prop) (z : Full) : Prop :=
  X.Compatible binds z ∧ X.HasRecord z.1.1 z.1.2.1 z.2 ∧
    ∀ o π, z.2 = some (o,π) → z.1.2.2.2.1 = o

def witnessReading (ext : X.Ext) : Option X.frame.CompositeWitness :=
  ext.bind fun y => X.frame.assembleWitness y.1 (X.core y.1 (y.2 0)) (X.read y.1 y.2)

/-- Read just the indicated opening from the actual plugin return. -/
def entry (o : Out) (π : X.Witnesses) (p : Fin P) (i : ℕ) : Option (F × F) :=
  (X.read o π p).getLeft?.bind fun y => y.1[i]?

/-- One successful raw issuance covers the entire authenticated vector
and every predicate, including repeated uses of a signed coordinate. -/
def Explains (z : Base) (u : X.frame.CompositeWitness) (M : Fin L → Msg) : Prop :=
  let o := z.2.2.2.1
  X.frame.BoundTo z.1 o ∧ M ∈ z.2.1 ∧ Issued X J z.1 M ∧
  X.frame.PublicHolds R o u ∧ u.core.values = X.frame.enc ∘ M ∧
  R.verify (I.pk z.1) (I.domain (I.pk z.1)) (X.frame.enc ∘ M) u.core.witness ∧
  (∀ a ∈ X.frame.disclosed o, M a.1 = a.2) ∧
  ∀ p, let ids := X.frame.selectedCoordinates o p
       let stmt := X.frame.statement p o
       List.Forall₂ (Opens X.frame.pg) ((X.frame.meaning p).commits stmt)
         (ids.map fun j => (X.frame.enc (M j),u.blind j)) ∧
       R.predicate p stmt (ids.map (X.frame.enc ∘ M)) (u.aux p)

def Recovered (z : Full) : Prop :=
  let o := z.1.2.2.2.1
  ∃ (π : X.Witnesses) (u : X.frame.CompositeWitness) (M : Fin L → Msg),
    z.2 = some (o,π) ∧ X.witnessReading z.2 = some u ∧
    X.frame.ExactReturns o (X.core o (π 0)) (X.read o π) u ∧
    X.frame.scan z.1.2.1 u.core.values = some M ∧ Explains X J R z.1 u M ∧
    ∀ p i, entry X o π p i = ((X.frame.selectedCoordinates o p)[i]?).map
      (fun j => (X.frame.enc (M j),u.blind j))

theorem overlap {z : Full} (good : Recovered X J R z)
    (p q : Fin P) (i j : ℕ) (coord : Fin L)
    (left : (X.frame.selectedCoordinates z.1.2.2.2.1 p)[i]? = some coord)
    (right : (X.frame.selectedCoordinates z.1.2.2.2.1 q)[j]? = some coord) :
    ∃ (π : X.Witnesses) (u : X.frame.CompositeWitness) (M : Fin L → Msg),
      let op := (X.frame.enc (M coord),u.blind coord)
      z.2 = some (z.1.2.2.2.1,π) ∧ X.witnessReading z.2 = some u ∧
      X.frame.scan z.1.2.1 u.core.values = some M ∧
      entry X z.1.2.2.2.1 π p i = some op ∧ entry X z.1.2.2.2.1 π q j = some op := by
  obtain ⟨π,u,M,saved,read,_,scan,_,entries⟩ := good
  exact ⟨π,u,M,saved,read,scan,by rw [entries,left]; rfl,by rw [entries,right]; rfl⟩

variable [DecidableEq Chal]

theorem of_certified (binds : ∀ i, Stmt i → Nonce → Prop)
    (impl : ∀ k, X.frame.Implements R k)
    (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (sound : X.Sound) {z : Full} (accepted : X.Accepted binds z.1)
    (loggedAll : ∀ M ∈ z.1.2.1, X.Issued J z.1.1 M)
    (cert : X.Certified binds z) :
    X.Recovered J R z := by
  obtain ⟨_,⟨o,π,saved,ret⟩,same⟩ := cert
  have eq := same o π saved
  subst o
  have ok := (Bool.and_eq_true_iff.mp accepted.1).1
  have domain := sound.domain z.1.2.2.2.1 ok
  obtain ⟨u,reading,actual,holds,M,scan,mem,_,encoded,raw⟩ :=
    X.frame.publicOfReturned R z.1.1 z.1.2.2.2.1 _ _ _ (impl _)
      (fun m h => sound.issuance m h _ ok) ⟨accepted.2.1,domain⟩
      (sound.wired _ ok) (shape _ ok) ret
  have read : X.witnessReading z.2 = some u := by rw [saved]; exact reading
  refine ⟨π,u,M,saved,read,actual,scan,
    ⟨⟨accepted.2.1,domain⟩,mem,loggedAll M mem,holds,encoded,?_,raw,?_⟩,?_⟩
  · have verify := holds.2.2.1
    rw [domain,accepted.2.1,encoded] at verify
    exact verify
  · intro p
    have result := (holds.2.2.2.2.2 p).2.2
    rw [encoded] at result
    exact result
  · intro p i
    rw [entry,actual.2.2 p,encoded]
    simp only [Sum.getLeft?,Option.bind_some,List.getElem?_map]
    rfl

end Socket.Credential.Mixed
