-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.JointRecovery
import Socket.Credential.PublicProbability

/-! # Public witness recovery for the retained original

Use one public map on the original output and the returned sibling
proofs. The challenger checks that the witness authenticates the
encoded record and satisfies every wired predicate. One record in the
original successful log covers all those predicates. The verifier
receives none of the extracted secrets. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  [Field F] [AddCommGroup G] [Module F G] {Nonce R₁ R₂ : Type}
  (X : Pair I G Msg S)

/-- The only inputs are the public algorithm parameters and the extractor's
output. No log, secret issuer key or existential selection of witnesses. -/
def witnessReading (ext : ExtOut Out Proof) : Option X.frame.CompositeWitness :=
  ext.bind fun y => X.frame.assembleWitness y.1 (X.core y.1 (y.2 0)) (X.read y.1 y.2)

/-- All checks use the saved original o, including the credential record,
the public verification relation, the plug-in statements and the opening
at each signed position. Verification answers remain in the trace. -/
def PublicExplanation (R : X.frame.PublicRelation)
    (z : (I.Key × List (Fin L → Msg) × Nonce × Out × (Fin (P+1) → Chal)) × ExtOut Out Proof) :
    Prop :=
  let o := z.1.2.2.2.1
  let log := z.1.2.1
  ∃ (π : ∀ i, Proof i) (u : X.frame.CompositeWitness) (M : Fin L → Msg),
    z.2 = some (o,π) ∧ X.witnessReading z.2 = some u ∧
    X.frame.ExactReturns o (X.core o (π 0)) (X.read o π) u ∧ X.frame.PublicHolds R o u ∧
    X.frame.scan log u.core.values = some M ∧ M ∈ log ∧ X.frame.admits M ∧
    u.core.values = X.frame.enc ∘ M ∧ (∀ a ∈ X.frame.disclosed o, M a.1 = a.2)

theorem certified_explains (R : X.frame.PublicRelation) (sound : X.Sound)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop) {z} (cert : X.Certified binds z) :
    X.PublicExplanation R z := by
  obtain ⟨hit,ret,same⟩ := cert
  obtain ⟨o,π,hπ,u,hu,actual,holds,M,scan,mem,adm,encoded,raw⟩ :=
    X.candidate_public R sound impl shape binds _ _ _ _ _ hit ret
  have original := same o π hπ
  subst o
  refine ⟨π,u,M,hπ,?_,actual,holds,scan,mem,adm,encoded,raw⟩
  rw [hπ]
  exact hu

variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
  [SampleableType Nonce] [Inhabited Msg] [Fintype Nonce]
  (J : Issuance I R₁ R₂) (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

/-- Joint, unconditioned recovery for the public committed-disclosure
relation and every plug-in. The event also includes failures on inputs
where *another* witness or another satisfying record already exists. -/
theorem jointPublicRecovery (R : X.frame.PublicRelation)
    (impl : ∀ k, X.frame.Implements R k) (shape : ∀ o, S.ok o = true → X.frame.SetLayout o)
    (binds : ∀ i, Stmt i → Nonce → Prop)
    (ν : Fin (P+1) → ℕ) (hν : NonceBound binds ν)
    {d ℓ : ℕ} (hd : HashMult S d) (hκ : ∀ i, (X.slots i).Bound ∧ (X.slots i).ell ≤ ℓ)
    (sound : X.Sound) (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> X.retained J A q₂ =ᵈ X.original J A) ∧
    Pr{let z ← X.retained J A q₂}[X.Accepted binds z.1.1 ∧ ¬ X.PublicExplanation R z.1] ≤
      (q₁ * ∑ i, ν i : ℝ≥0∞) / Fintype.card Nonce +
        (d * (q₂ + (P + 1)) * ℓ : ℝ≥0∞) / Fintype.card Chal + X.reductions J A q₂ ∧
    expRuns (X.retained J A q₂) ≤ 1 + (d * (q₂ + (P + 1)) : ℝ≥0∞) := by
  obtain ⟨marginal,fail,cost⟩ := X.jointRecovery J A q₂ binds ν hν hd hκ sound q₁ hq₁ hq₂
  exact ⟨marginal,(prEvent_mono _ _ _ (fun _ h =>
    ⟨h.1,fun c => h.2 (X.certified_explains R sound impl shape binds c)⟩)).trans fail,cost⟩

end Socket.Credential.Pair
