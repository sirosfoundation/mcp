-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OnlinePublic

/-! # The recorded vector in a public pair extraction

Every element of the raw log in a supported run has an admissible
input and a successful reply on a supported signing draw. The issuer
uses its own registered domain. The authentication recovered by the
core can differ from the actual reply. -/

namespace Socket.Credential.Pair.ReplayRecord
open Star OracleComp OracleSpec ENNReal

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  {Nonce R₁ R₂ T : Type}
  (X : Pair I G Msg S) (J : FreshSigner I R₁ R₂ T)

def Issued (k : I.Key) (M : Fin L → Msg) : Prop :=
  X.frame.admits M ∧ ∃ t ∈ support (J.draw k), ∃ reply,
    J.returns k t (X.frame.enc ∘ M) = some reply

section Prefix
variable [DecidableEq H] [SampleableType Chal]

/-- Policy rejections leave the log unchanged. A forwarded refusal
consumes the fresh draw but also leaves the log unchanged. -/
theorem logged (k : I.Key) {α : Type}
    (a : OracleComp (Phase1Spec H Chal R₂ R₁ Msg L) α)
    (σ : Cache H Chal) (log : List (Fin L → Msg))
    (prior : ∀ M ∈ log, Issued X J k M)
    {z} (hz : z ∈ support ((simulateQ (J.onlinePhase k X.frame.enc X.frame.admits) a).run
      (σ,log))) :
    ∀ M ∈ z.2.2, Issued X J k M := by
  classical
  induction a using OracleComp.inductionOn generalizing σ log with
  | pure _ =>
    rw [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact prior
  | query_bind i f ih =>
    rw [simulateQ_bind,StateT.run_bind,simulateQ_spec_query,mem_support_bind_iff] at hz
    obtain ⟨step,hs,hz⟩ := hz
    refine ih step.1 step.2.1 step.2.2 ?_ hz
    rcases i with c | m
    · simp only [FreshSigner.onlinePhase,StateT.run,mem_support_bind_iff,
        support_pure,Set.mem_singleton_iff] at hs
      obtain ⟨_,_,rfl⟩ := hs
      exact prior
    · by_cases admitted : X.frame.admits m
      · simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_left admitted,
          mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hs
        obtain ⟨ticket,draw,rfl⟩ := hs
        intro M mem
        simp only [Machine.record] at mem
        split at mem
        · rcases List.mem_cons.mp mem with rfl | old
          · exact ⟨admitted,ticket,draw,Option.isSome_iff_exists.mp (by assumption)⟩
          · exact prior M old
        · exact prior M mem
      · simp only [FreshSigner.onlinePhase,StateT.run,ite_eq_right admitted,
          support_pure,Set.mem_singleton_iff] at hs
        subst step
        exact prior

variable [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Nonce]
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

theorem supported {z} (hz : z ∈ support (X.onlineRetained J A q₂)) :
    z.1.1.1 ∈ support J.keyGen ∧ ∀ M ∈ z.1.1.2.1, Issued X J z.1.1.1 M := by
  simp only [onlineRetained,onlineStart,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff,support_map] at hz
  obtain ⟨_,⟨k,hk,⟨st,σ,log⟩,phase,rfl⟩,n,_,r,_,rfl⟩ := hz
  exact ⟨hk,logged X J k (A.phase1 (I.pk k)) (fun _ => none) [] (by simp) phase⟩

/-- Erasing the original and the verifier answers leaves the actual
first-accepting extraction, including its counted phase-two executions. -/
theorem extractor :
    (fun z => (here z.1,z.2)) <$> X.onlineRetained J A q₂ = X.onlineRecovery J A q₂ := by
  simp only [onlineRetained,onlineRecovery,map_bind,Functor.map_map]
  refine bind_congr fun ⟨k,st,σ,log⟩ => bind_congr fun n => ?_
  rw [← Trace.forget_law,Functor.map_map]
  rfl

end Prefix

variable [Field F] [AddCommGroup G] [Module F G] (R : X.frame.PublicRelation)
local notation "Base" => I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)
local notation "Full" => (Base) × ExtOut Out Proof

/-- Read just the indicated opening from the actual plugin return. -/
def entry (o : Out) (π : ∀ i, Proof i) (p : Fin P) (i : ℕ) : Option (F × F) :=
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
  ∃ (π : ∀ i, Proof i) (u : X.frame.CompositeWitness) (M : Fin L → Msg),
    z.2 = some (o,π) ∧ X.witnessReading z.2 = some u ∧
    X.frame.ExactReturns o (X.core o (π 0)) (X.read o π) u ∧
    X.frame.scan z.1.2.1 u.core.values = some M ∧ Explains X J R z.1 u M ∧
    ∀ p i, entry X o π p i = ((X.frame.selectedCoordinates o p)[i]?).map
      (fun j => (X.frame.enc (M j),u.blind j))

theorem overlap {z : Full} (good : Recovered X J R z)
    (p q : Fin P) (i j : ℕ) (coord : Fin L)
    (left : (X.frame.selectedCoordinates z.1.2.2.2.1 p)[i]? = some coord)
    (right : (X.frame.selectedCoordinates z.1.2.2.2.1 q)[j]? = some coord) :
    ∃ (π : ∀ i, Proof i) (u : X.frame.CompositeWitness) (M : Fin L → Msg),
      let op := (X.frame.enc (M coord),u.blind coord)
      z.2 = some (z.1.2.2.2.1,π) ∧ X.witnessReading z.2 = some u ∧
      X.frame.scan z.1.2.1 u.core.values = some M ∧
      entry X z.1.2.2.2.1 π p i = some op ∧ entry X z.1.2.2.2.1 π q j = some op := by
  obtain ⟨π,u,M,saved,read,_,scan,_,entries⟩ := good
  exact ⟨π,u,M,saved,read,scan,by rw [entries,left]; rfl,by rw [entries,right]; rfl⟩

variable [DecidableEq Chal]
theorem of_explanation (binds : ∀ i, Stmt i → Nonce → Prop)
    (sound : X.Sound) {z : Full} (accepted : X.Accepted binds z.1)
    (loggedAll : ∀ M ∈ z.1.2.1, Issued X J z.1.1 M)
    (ok : X.PublicExplanation R z) :
    Recovered X J R z := by
  obtain ⟨π,u,M,saved,read,actual,holds,scan,mem,_,encoded,raw⟩ := ok
  have domain := sound.domain z.1.2.2.2.1 (Bool.and_eq_true_iff.mp accepted.1).1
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

end Socket.Credential.Pair.ReplayRecord
