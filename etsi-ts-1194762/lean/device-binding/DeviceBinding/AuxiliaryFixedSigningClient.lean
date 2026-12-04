-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryOriginalSigningLog

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot ENNReal

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Public-key-only adversary for the fixed public tables. Both passes run
as in the physical pair, also on a rejected first pass. The original score
guards both the target and the reported candidate. -/
noncomputable def fixedSigningClient (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (table : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) : Signing.LateReplayClient P256Scalar P256Point ByteArray where
  State := (Obs × SigningLog) × ReplayMemo
  original Q := (fun z => (if registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce z.1 then
                some (signingTarget v.device z.1.1.output) else none,z)) <$>
    fixedClient table (joinedShake outsideShake x.1) (tapePass (observePublicPass (profile := profile) pg v parsed
      (wallet Q)) (fixedTape.empty,fun _ => none))
  replays Q z :=
    let pass := observePublicPass (profile := profile) pg v parsed (wallet Q)
    (fun b => if registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce z.1 then
      (ShakeFork.registeredSearch (profile := profile) pg v valid Q z.1.1 b.1.1).1 else none) <$>
      fixedClient table (registeredChoice outsideShake x pass z.1).1 (tapePass pass z.2)

theorem fixedSigningClient_replayBudget (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (table : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) (Q : P256Point) (s : Nat)
    (budget : IsQueryBoundP (wallet Q) (fun t => physicalSignCost t = true) s) :
    let client := fixedSigningClient (profile := profile) pg v GT HT valid k schemaWidth nonce table outsideShake x parsed wallet
    ∀ z, IsQueryBoundP (client.replays Q z) (fun t => t.isRight = true) s := by
  intro client z
  change IsQueryBoundP (_ <$> _) _ _
  rw [isQueryBoundP_map_iff]
  exact fixedClient_signBudget _ _ _ _ (observedTapePass_signBudget (profile := profile) pg v parsed (wallet Q) s budget z.2)

/-- The measured physical candidate induces exactly the usual late-signature
experiment at fixed tables, including the full physical log. The public
digest in the report is used only at the original signing message. -/
theorem fixedSigningClient_report (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (table : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) (secret : P256Scalar) :
    let Q := secret • p256Generator
    let pass := observePublicPass (profile := profile) pg v parsed (wallet Q)
    let pair := physicalPair table (joinedShake outsideShake x.1) pass (registeredChoice outsideShake x pass)
    let signer := Signing.signingImpl p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret
    (fun r => (physicalCandidate (profile := profile) pg v GT HT valid k schemaWidth nonce Q r).1) <$>
      (simulateQ signer pair).run [] =ᵈ
      Signing.lateReplayRun p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ table) secret
        (fixedSigningClient (profile := profile) pg v GT HT valid k schemaWidth nonce table outsideShake x parsed wallet) := by
  intro Q pass pair signer
  simp only [pair, physicalPair,Signing.lateReplayRun,fixedSigningClient,simulateQ_bind,simulateQ_map,
    simulateQ_pure,StateT.run_bind,StateT.run_map,StateT.run_pure,map_bind,map_pure,bind_map_left]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  intro z hz
  have synced := original_tape_log_exact table (joinedShake outsideShake x.1) secret pass z hz
  obtain ⟨⟨a,memo⟩,initial⟩ := z
  change a.2 = initial at synced
  subst initial
  apply _root_.EvalDistEq.bind_right
  intro y
  rfl

/-- The selected physical experiment at fixed public tables reduces to the
full-log strong ECDSA experiment modulo sign. Only the replay signing budget
appears in the late-point term. The adversary receives the public key. -/
theorem fixed_physical_candidate_le_strong (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (table : ByteArray → BindingDigest)
    (outsideShake : ByteArray → Prefix128) (x : Sample) (parsed : ParsedBindingTail pg v)
    (wallet : P256Point → OracleComp Client Out) (secret : P256Scalar) (nonzero : secret ≠ 0)
    (fallback : ByteArray) (s : Nat) (budget : IsQueryBoundP (wallet (secret • p256Generator))
      (fun t => physicalSignCost t = true) s) :
    let Q := secret • p256Generator
    let hash := InnerDigestSigning.p256Representative ∘ table
    let pass := observePublicPass (profile := profile) pg v parsed (wallet Q)
    let pair := physicalPair table (joinedShake outsideShake x.1) pass (registeredChoice outsideShake x pass)
    let signer := Signing.signingImpl p256XModOrder p256Generator hash secret
    let report := fun r => (physicalCandidate (profile := profile) pg v GT HT valid k schemaWidth nonce Q r).1
    let client := fixedSigningClient (profile := profile) pg v GT HT valid k schemaWidth nonce table outsideShake x parsed wallet
    Pr{let r ← (simulateQ signer pair).run []}[Signing.LateOriginalWin p256XModOrder p256Generator Q hash (report r)] ≤
      Pr{let z ← (simulateQ signer (Signing.lateForgeryReduction client fallback Q)).run []}[
        Signing.StrongWin p256XModOrder p256Generator Q hash z.2 z.1.1 z.1.2] +
        s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  intro Q hash pass pair signer report client
  have law := (fixedSigningClient_report (profile := profile) pg v GT HT valid k schemaWidth nonce table outsideShake
    x parsed wallet secret).prEvent_eq (Signing.LateOriginalWin p256XModOrder p256Generator Q hash)
  rw [prEvent_map] at law
  refine law.le.trans ?_
  exact Signing.lateOriginalWin_le_reduction p256XModOrder p256Generator hash secret p256Generator_ne_zero
    client fallback s (p256Order - 9)
    (fixedSigningClient_replayBudget (profile := profile) pg v GT HT valid k schemaWidth nonce table outsideShake x
      parsed wallet Q s budget)
    (fun m => p256_usableNonces_lower secret (hash m) nonzero)

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
