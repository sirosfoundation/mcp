-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerCandidateLaw

/-! # Attribution of a joint extracted device proof at a live BBS issuer -/
namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket Star ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

variable {G1 Tom Out : Type} {L limbs coreCount : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1) (messageHash : ByteArray → P256Scalar) (GT HT : Tom)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Output" => Out × (Fin 4 → MixedChallenge profile limbs cfg.reps cfg.bc)
local notation "RawPair" => Option ((Output × Signing.Log P256Scalar ByteArray) × ReplayProofAt v.codec v.scalar profile)
local notation "X" => socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins

/-- These cases require a core key exposure, a generator relation, a
binding collision, or a valid signature at a different issuer domain. -/
def residualCredentialBreak (k : I.K) (o : Output) (π : ReplayProofAt v.codec v.scalar profile) : Prop :=
  selectedSigningBreak v.device v.scalar p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins k o π ∨
    ∃ ops m A e, (X).coreRes o (π 0) = .sig ops m A e ∧
      SigEq v.core.sg (v.core.domain ((v.scalar 0).statement o.1)) (I.sk k) m A e ∧
      v.core.domain ((v.scalar 0).statement o.1) ≠ I.dom (I.pk k)

theorem enrolledPair_attribution (k : I.K) (positions : Fin limbs → Fin L) (values : List Nat) (raw : RawPair)
    (bad : Signing.pairBreak
      (offPolicyAuthenticationBad (profile := profile) v.device v.scalar messageHash pg GT HT v.ok v.core v.plugins k positions values) raw) :
    Signing.pairBreak (residualCredentialBreak (profile := profile) pg messageHash GT HT v k) raw ∨
      let z := extractedCredential (profile := profile) pg messageHash GT HT v raw
      SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) z.1 z.2.1 z.2.2 ∧
        OffPolicy (I := I) k positions values (I.dom (I.pk k)) z.1 := by
  obtain ⟨o,π,rfl,h | ⟨ops,m,A,e,hcore,hsig,hpol⟩⟩ := bad
  · exact Or.inl ⟨o,π,rfl,Or.inl h⟩
  · by_cases hd : v.core.domain ((v.scalar 0).statement o.1.1) = I.dom (I.pk k)
    · rw [hd] at hsig hpol
      exact Or.inr (by simpa only [extractedCredential_sig pg messageHash GT HT v o.1 o.2 π hcore] using And.intro hsig hpol)
    · exact Or.inl ⟨o,π,rfl,Or.inr ⟨ops,m,A,e,hcore,hsig,hd⟩⟩

open Classical in
noncomputable def residualCredentialTrial (P : PreNonceProver profile limbs cfg.reps cfg.bc Out)
    (secret : P256Scalar) (k : I.K) (q : Nat) : ProbComp Bool :=
  let layout := socket (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok v.core v.plugins
  let S := setting (profile := profile) v.codec v.scalar v.device p256_order_annihilates messageHash pg GT HT v.ok
  (fun z => decide (Signing.pairBreak (residualCredentialBreak pg messageHash GT HT v k) z.1)) <$>
    Signing.deviceRun p256XModOrder p256Generator messageHash secret
      (Signing.signingExtract S layout.slot (Signing.decorateSignedMixed (keys v.codec v.scalar v.device)
        (P (secret • p256Generator))) (q + 4))

private theorem splitEvents {α : Type} (pc : ProbComp α) (p l r : α → Prop)
    (h : ∀ a, p a → l a ∨ r a) :
    Pr{let x ← pc}[p x] ≤ Pr{let x ← pc}[l x] + Pr{let x ← pc}[r x] :=
  (prEvent_mono pc p (fun a => l a ∨ r a) h).trans (prEvent_or_le pc l r)

theorem livePolicyBreak_residual_or_forge (P : PreNonceProver profile limbs cfg.reps cfg.bc Out)
    (secret : P256Scalar) (k : I.K) (positions : Fin limbs → Fin L) (values : List Nat) (q : Nat) :
    Pr{let b ← livePolicyBreak pg messageHash GT HT v P secret k positions values q}[b = true] ≤
      Pr{let b ← residualCredentialTrial pg messageHash GT HT v P secret k q}[b = true] +
      Pr{let z ← nativeCredentialTrial pg messageHash GT HT v secret P q}[
        SigEq v.core.sg (I.dom (I.pk k)) (I.sk k) z.1 z.2.1 z.2.2 ∧
        OffPolicy (I := I) k positions values (I.dom (I.pk k)) z.1] := by
  classical
  simp only [livePolicyBreak, residualCredentialTrial, nativeCredentialTrial, bind_pure_comp, prEvent_norm, decide_eq_true_eq]
  apply splitEvents
  intro z h
  exact enrolledPair_attribution pg messageHash GT HT v k positions values z.1 h

end DeviceBinding.CanonicalFourSlot
