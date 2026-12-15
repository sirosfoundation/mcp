-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.Pair
import Socket.Credential.Forward
import Socket.FirstAccepting.Theorem
import Socket.Proofs.Unforge.Theorem

/-! # The signature-parametric pair extraction experiment

Adapted from G9's first-accepting reductions. The public oracle adversary
sees a public key and receives only the successful or refused signatures.
Its output omits the private challenger transcript and the issuer log. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Pair
open Star

variable {F G Msg H Chal Out : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
variable {Nonce R₁ R₂ : Type} [SampleableType Nonce]
variable (X : Pair I G Msg S) (J : Issuance I R₁ R₂)
  (A : UnfAdv H Chal R₂ R₁ Msg Nonce Out I.Public L) (q₂ : ℕ)

/-- Self-play with a fixed key. Keep the nonce, raw log and complete-run count. -/
noncomputable def recoveryK (k : I.Key) :
    ProbComp ((List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let (st, σ, log) ← (simulateQ (phase1Impl (J.offer X.frame.enc X.frame.admits k)) (A.phase1 (I.pk k))).run
    ((fun _ => none), [])
  let n ← $ᵗ Nonce
  (fun r => ((log, n, r.1), r.2)) <$> FirstAccepting.extract S X.slots q₂ (phase2Prover A st σ n)

noncomputable def recovery :
    ProbComp ((I.Key × List (Fin L → Msg) × Nonce × ExtOut Out Proof) × ℕ) := do
  let k ← J.keyGen
  (fun r => ((k, r.1), r.2)) <$> recoveryK X J A q₂ k

/-- Only phase one can extend the external signing log. -/
noncomputable def forwarded (pk : I.Public) :
    OracleComp (unifSpec + Issuance.Send F R₁ R₂ L) (ExtOut Out Proof) := do
  let (st, σ) ← (simulateQ (Issuance.forward X.frame.enc X.frame.admits) (A.phase1 pk)).run (fun _ => none)
  let n ← liftComp ($ᵗ Nonce) (unifSpec + Issuance.Send F R₁ R₂ L)
  liftComp (Prod.fst <$> FirstAccepting.extract S X.slots q₂ (phase2Prover A st σ n)) (unifSpec + Issuance.Send F R₁ R₂ L)

/-- Exact equality including the order and multiplicity of successful issuances. -/
theorem forwarded_world (k : I.Key) :
    (simulateQ (J.signImpl k) (forwarded X A q₂ (I.pk k))).run [] =
      (fun z => (z.1.2.2, z.1.1.map fun M i => X.frame.enc (M i))) <$> recoveryK X J A q₂ k := by
  have h := Issuance.phase1_world J k X.frame.enc X.frame.admits (A.phase1 (I.pk k)) (fun _ => none) []
  simp only [List.map_nil] at h
  simp only [forwarded, recoveryK, simulateQ_bind, StateT.run_bind, h, bind_map_left, map_bind]
  refine bind_congr fun ⟨st, σ, log⟩ => ?_
  simp only [Issuance.signImpl_liftComp, bind_map_left, Functor.map_map]

/-- Every entry of this particular log was admitted and signed under the sampled key. -/
theorem recovery_log (q₁ : ℕ)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    {z} (hz : z ∈ support (recovery X J A q₂)) :
    ∀ M ∈ z.1.2.1, J.Issued X.frame.enc X.frame.admits z.1.1 M := by
  simp only [recovery, recoveryK, map_bind, Functor.map_map, mem_support_bind_iff, support_map] at hz
  obtain ⟨k, -, ⟨st, σ, log⟩, hphase, n, -, r, -, rfl⟩ := hz
  exact (J.prefixInvariant X.frame.enc X.frame.admits k _ q₁ (hq₁ _) _ hphase).2

end Socket.Credential.Pair
