-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateAttribution
import DeviceBinding.DateSelectedPS
import Socket.Credential.Budget

/-! # From retained DATE evidence to a claim on the original issuance log

Projection to the original experiment erases every replay and every
extractor output. An optional extra public check may restrict the joint
event, for instance by recomputing a digest. This does not turn the
check into a fact about the previous acceptance predicate.
-/

namespace DeviceBinding.DateComparison.Slot
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L : ℕ} {Msg H Out Nonce : Type} {I : Scheme BLSScalar L}
  {Stmt Proof Commit : Fin 2 → Type}
  {S : StarSetting 2 Stmt Proof Commit H FieldWord Out}
  {X : Pair I BlsG1 Msg S} {R : X.frame.PublicRelation} (slot : Slot X R)
local notation "Original" => I.Key × List (Fin L → Msg) × Nonce × Out × (Fin 2 → FieldWord)

def Backed (z : Original) : Prop :=
  let o := z.2.2.2.1
  ∃ (M : Fin L → Msg) (u : X.frame.CompositeWitness),
    let m := X.frame.enc (M slot.index)
    M ∈ z.2.1 ∧ X.frame.admits M ∧ (∀ a ∈ X.frame.disclosed o, M a.1 = a.2) ∧
    X.frame.PublicHolds R o u ∧ u.core.values = X.frame.enc ∘ M ∧
    Opens X.frame.pg (slot.point o) (m,u.blind slot.index) ∧
    m.val = slot.packed (u.aux 0) ∧ slot.lo ≤ m.val ∧ m.val ≤ slot.hi

theorem of_issued {z : Original} {out : ExtOut Out Proof}
    (ok : slot.IssuedDate (z,out)) : slot.Backed z := by
  obtain ⟨_,u,M,_,_,_,holds,_,mem,adm,encoded,raw,_,op,packed,low,high⟩ := ok
  exact ⟨M,u,mem,adm,raw,holds,encoded,op,packed,low,high⟩

variable [DecidableEq H] [SampleableType Nonce] [Fintype Nonce]
  [Inhabited Msg] [DecidableEq Msg]
  {R₁ R₂ T : Type} (J : FreshSigner I R₁ R₂ T)
  (A : UnfAdv H FieldWord R₂ R₁ Msg Nonce Out I.Public L)
  (q₁ q₂ s : ℕ) (binds : ∀ i, Stmt i → Nonce → Prop)

/-- Both events use the same numerical charge. They are separate bounds.
The signature witnessed by Backed need not be the issuer's original
signature object, even though its whole vector is a successful record. -/
def Contract : Prop :=
  let error := (2 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
    ((q₂ + 2) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + X.onlineScans J A q₂
  slot.Guarantee J A q₁ q₂ binds ∧
  (∀ test : I.Public → Nonce → Out → Prop,
    Pr{let z ← X.onlineOriginal J A}[X.Accepted binds z ∧
      test (I.pk z.1) z.2.2.1 z.2.2.2.1 ∧ ¬ slot.Backed z] ≤ error) ∧
  ∀ pk, IsQueryBoundP (X.forger A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP (X.reporter A q₂ pk) (fun q => q.isRight = true) s

theorem contract (ok : slot.Guarantee J A q₁ q₂ binds)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s) :
    slot.Contract J A q₁ q₂ s binds := by
  refine ⟨ok,fun test => ?_,X.issuer_calls A q₂ s hs⟩
  rw [← ok.1.prEvent_eq,prEvent_map]
  refine (prEvent_mono _ _ _ ?_).trans ok.2.1
  intro z h
  exact ⟨h.1,fun v => h.2.2 (slot.of_issued v)⟩

end DeviceBinding.DateComparison.Slot
