-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkReplay
import DeviceBinding.ShakeForkCandidate
import DeviceBinding.SharedShaDeviceSocket

/-! # A one-replay search on the registered verifier

After a successful original pass, draw a fresh 128-bit word and replay the
same prover and verifier on its original coin and signing cache, replacing
only the SHAKE answer at the original bit address. The search reads the
two actual responses, the enrolled public key, and the original observation.
-/
namespace DeviceBinding.SharedShaReplay.ShakeFork

open OracleComp OracleSpec SharedShaXmd Socket CanonicalFourSlot ENNReal

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

local notation "Observation" => InnerDigestNative.Observation Out limbs cfg.reps

private def freshWord : OracleComp Client Prefix128 :=
  (Fin.cast (by decide : (2 ^ 128 - 1) + 1 = 2 ^ 128)) <$>
    (Client.query (.inl (.inl (2 ^ 128 - 1))) : OracleComp Client _)

noncomputable def registeredSearch (valid : cfg.Valid) (Q : P256Point) (a b : Observation) :
    Option (Signing.Signature P256Scalar) × Nat :=
  let target := signingTarget v.device a.output
  let left := observedDeviceProof (profile := profile) pg v valid a
  let right := observedDeviceProof (profile := profile) pg v valid b
  smBitForkSearch p256_order_annihilates Q target.presentedK
    (InnerDigestSigning.p256Representative a.inner) left.2.2.smBit right.2.2.smBit
    (fun j => ((v.device.response a.output).sm j).alpha)
    (fun j => ((v.device.response b.output).sm j).alpha)

/-- The prover may query every public primitive directly before verification.
The existing typed registered pass is recovered by lowering its source program. -/
noncomputable def observePublicPass (parsed : ParsedBindingTail pg v) (prover : OracleComp Client Out) :
    OracleComp Client Observation :=
  prover >>= observe (profile := profile) pg v parsed

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observePublicPass_source (parsed : ParsedBindingTail pg v)
    (prover : OracleComp (InnerDigestNative.Source limbs cfg.reps) Out) :
    observePublicPass (profile := profile) pg v parsed (source prover) =
      registeredPass (profile := profile) pg v parsed prover := rfl

private theorem seqFin_signFree {A : Type} : ∀ {n : Nat} (f : Fin n → OracleComp Client A),
    (∀ i, IsQueryBoundP (f i) (fun t => physicalSignCost t = true) 0) →
      IsQueryBoundP (Star.seqFin f) (fun t => physicalSignCost t = true) 0
  | 0, _, _ => isQueryBoundP_pure _ _ _
  | _ + 1, f, h => isQueryBoundP_bind (n := 0) (m := 0) (h 0) (fun _ _ =>
      isQueryBoundP_bind (n := 0) (m := 0) (seqFin_signFree (fun i => f i.succ) (fun i => h i.succ))
        (fun _ _ => isQueryBoundP_pure _ _ _))

private theorem words_signFree (profile : Profile) (limbs reps : Nat) (digest : BindingDigest) :
    IsQueryBoundP (verifierWords profile limbs reps digest) (fun t => physicalSignCost t = true) 0 := by
  cases profile <;> unfold verifierWords <;> dsimp only
  all_goals
    apply isQueryBoundP_bind (n := 0) (m := 0) (seqFin_signFree _ (fun _ => seqFin_signFree _ (fun _ => derivation_signFree _)))
    intro _ _
    apply isQueryBoundP_bind (n := 0) (m := 0) (derivation_signFree _)
    intro _ _
  case separatePA =>
    apply isQueryBoundP_bind (n := 0) (m := 0) (seqFin_signFree _ (fun _ => derivation_signFree _))
    intro _ _
    exact isQueryBoundP_bind (n := 0) (m := 0) (derivation_signFree _) (fun _ _ =>
      isQueryBoundP_bind (n := 0) (m := 0) (derivation_signFree _) (fun _ _ => isQueryBoundP_pure _ _ _))
  case sharedBit =>
    simp only [pure_bind]
    exact isQueryBoundP_bind (n := 0) (m := 0) (derivation_signFree _) (fun _ _ =>
      isQueryBoundP_bind (n := 0) (m := 0) (derivation_signFree _) (fun _ _ => isQueryBoundP_pure _ _ _))

omit [AddCommGroup Tom] [Module TomScalar Tom] in
private theorem observe_signFree (parsed : ParsedBindingTail pg v) (out : Out) :
    IsQueryBoundP (observe (profile := profile) pg v parsed out) (fun t => physicalSignCost t = true) 0 := by
  unfold observe
  have scalarFree (i : Fin 3) : IsQueryBoundP (scalar (registeredScalarAddress pg v i out))
      (fun t => physicalSignCost t = true) 0 :=
    (isQueryBoundP_query_iff _ _ 0).2 (fun hc => by cases hc)
  apply isQueryBoundP_bind (n := 0) (m := 0) (seqFin_signFree _ scalarFree)
  intro _ _
  have direct (key : ByteArray) : IsQueryBoundP (sha key) (fun t => physicalSignCost t = true) 0 :=
    (isQueryBoundP_query_iff _ _ 0).2 (fun hc => by cases hc)
  apply isQueryBoundP_bind (n := 0) (m := 0) (direct _)
  intro _ _
  apply isQueryBoundP_bind (n := 0) (m := 0) (direct _)
  intro digest _
  exact isQueryBoundP_bind (n := 0) (m := 0) (words_signFree profile limbs cfg.reps digest) (fun _ _ => isQueryBoundP_pure _ _ _)

omit [AddCommGroup Tom] [Module TomScalar Tom] in
theorem observedTapePass_signBudget (parsed : ParsedBindingTail pg v) (prover : OracleComp Client Out)
    (s : Nat) (budget : IsQueryBoundP prover (fun t => physicalSignCost t = true) s) (memo : ReplayMemo) :
    IsQueryBoundP (tapePass (observePublicPass (profile := profile) pg v parsed prover) memo)
      (fun t => physicalSignCost t = true) s := by
  have eq : physicalSignCost = Signing.ReplayAuxiliary.baseCost Sum.isRight := by
    funext t
    rcases t with (n | m) | aux <;> rfl
  rw [eq]
  apply tapePass_signBudget
  rw [← eq]
  exact isQueryBoundP_bind (m := 0) budget (fun out _ => observe_signFree pg v parsed out)

/-- The physical algorithm has one original pass and at most one replay.
The decision to replay uses the original registered score and original log.
It needs no signing secret, transfer openings or auxiliary responses. -/
noncomputable def registeredOneReplay (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (parsed : ParsedBindingTail pg v)
    (prover : P256Point → OracleComp Client Out) : ReplayClient where
  State := Option (Observation × ReplayMemo)
  original Q := do
    let memo ← Signing.ReplayAuxiliary.embed (Signing.initSigningTape Q)
    let ((obs, log), memo') ← tapePass (observePublicPass (profile := profile) pg v parsed (prover Q)) memo
    if registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (obs, log) then
      pure (some (signingTarget v.device obs.output), some (obs, memo'))
    else pure (none, none)
  replays Q state := match state with
    | none => pure none
    | some (obs, memo) => do
      let word ← freshWord
      let ((child, _), _) ← replace (ShakeProjection.address obs.binding) word
        (tapePass (observePublicPass (profile := profile) pg v parsed (prover Q)) memo)
      pure (registeredSearch (profile := profile) pg v valid Q obs child).1

/-- All replay signing calls come from the single replayed pass. The random
replacement and the at-most-128 local candidate tests make no signing calls. -/
theorem registeredOneReplay_signBudget (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (parsed : ParsedBindingTail pg v)
    (prover : P256Point → OracleComp Client Out) (Q : P256Point) (s : Nat)
    (perPass : ∀ memo, IsQueryBoundP (tapePass (observePublicPass (profile := profile) pg v parsed (prover Q)) memo)
      (fun t => physicalSignCost t = true) s) :
    ∀ st, IsQueryBoundP ((registeredOneReplay (profile := profile) pg v GT HT valid k schemaWidth nonce parsed prover).replays Q st)
      (fun t => physicalSignCost t = true) s := by
  intro st
  cases st with
  | none => exact (isQueryBoundP_pure _ _ _).mono (Nat.zero_le _)
  | some pair =>
    rcases pair with ⟨obs, memo⟩
    change IsQueryBoundP (freshWord >>= _) _ s
    have noSign : IsQueryBoundP freshWord (fun t => physicalSignCost t = true) 0 := by
      rw [freshWord, isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [physicalSignCost])
    rw [← Nat.zero_add s]
    apply isQueryBoundP_bind (n := 0) (m := s) noSign
    intro word _
    exact isQueryBoundP_bind (m := 0) (signBudget _ _ _ s (perPass memo))
      (fun _ _ => isQueryBoundP_pure _ _ _)

/-- The byte-signature adversary spends at most twice the prover's signing
budget across all calls in its original pass and replay. -/
theorem registeredOneReplay_externalSignBudget (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (parsed : ParsedBindingTail pg v)
    (prover : P256Point → OracleComp Client Out) (Q : P256Point) (s : Nat)
    (budget : IsQueryBoundP (prover Q) (fun t => physicalSignCost t = true) s)
    (shake : ByteArray → Prefix128) (fallback : ByteArray) :
    let client := registeredOneReplay (profile := profile) pg v GT HT valid k schemaWidth nonce parsed prover
    IsQueryBoundP (externalLateAdversary shake client fallback Q) (fun t => publicPhysicalSignCost t = true) (s + s) := by
  apply externalLateAdversary_signBudget shake _ fallback Q s s
  · simp only [registeredOneReplay, Signing.initSigningTape, Signing.ReplayAuxiliary.embed,
      simulateQ_pure, pure_bind]
    apply isQueryBoundP_bind (m := 0) (observedTapePass_signBudget pg v parsed _ s budget _)
    rintro ⟨⟨obs, log⟩, memo⟩ _
    dsimp only
    split <;> exact isQueryBoundP_pure _ _ _
  · exact registeredOneReplay_signBudget pg v GT HT valid k schemaWidth nonce parsed prover Q s
      (observedTapePass_signBudget pg v parsed _ s budget)

/-- For this specific physical search, success on an originally unsigned
target yields a full-log byte-signature win, up to the late-point term for
one replay's signing budget. This is the recovery endpoint of the argument. -/
theorem registeredOneReplay_recovered_le_byteTrial (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (parsed : ParsedBindingTail pg v)
    (prover : P256Point → OracleComp Client Out)
    (secret : P256Scalar) (nonzero : secret ≠ 0) (shake : ByteArray → Prefix128)
    (fallback : ByteArray) (initial : Cache) (s : Nat)
    (proverBudget : IsQueryBoundP (prover (secret • p256Generator)) (fun t => physicalSignCost t = true) s) :
    let client := registeredOneReplay (profile := profile) pg v GT HT valid k schemaWidth nonce parsed prover
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (lateProgram secret shake client fallback) initial}[observedOriginalWin secret z] ≤
      Pr{let b ← PublicSigning.trial (externalLateAdversary shake client fallback) secret initial}[b = true] +
        s * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  exact PublicSigning.recovered_le_byteTrial secret nonzero shake _ fallback initial s
    (registeredOneReplay_signBudget pg v GT HT valid k schemaWidth nonce parsed prover _ s
      (observedTapePass_signBudget pg v parsed _ s proverBudget))

end DeviceBinding.SharedShaReplay.ShakeFork
