-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousPrefixBudgetCenter
import DeviceBinding.AnonymousProducerOriginal

/-! # The physical producer and frozen original retain the same public history -/

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Socket ENNReal AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

variable {honest controlled L width limbs : Nat} {G1 State Nonce : Type}
variable [SampleableType Nonce] (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (p : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)

/-- The producer's copied wallet pass preserves the exact public prehistory
as well as the original and its original signing logs. -/
theorem prepareView_recordedOriginal :
    (do let keys ← liftComp (sampleHonestKeys honest) MixedPublicReads
        (fun z => z.1.map (fun x => (x.1.original,x.2))) <$>
          runWallet keys (prepareView I schema chooseControlled pre p read wallet (honestPublicKey ∘ keys)) (fun _ => [])) =
      (fun z => z.1.map (fun x => (x,z.2))) <$>
        prefixRecordedOriginal I schema chooseControlled pre p read wallet := by
  let next (prepared : PublicPrefix schema I.PK G1 State honest controlled)
      (keys : Fin honest → EnrollmentSecret) (reads : List PrefixHashRead) :
      OracleComp MixedPublicReads (Option (Original schema I.PK Nonce G1 honest controlled × List PrefixHashRead)) := do
    let nonce ← liftComp ($ᵗ Nonce) MixedPublicReads
    let (wire,logs) ← runWallet keys (wallet prepared.walletState nonce) (fun _ => [])
    let obs ← runReader (Search.observationRead read p prepared.issuerKey nonce wire)
    pure (some (⟨prepared.registry,prepared.issued,prepared.issuerKey,prepared.domain,p,nonce,obs.wire,obs.accepted,logs⟩,
      reads))
  have strip (keys : Fin honest → EnrollmentSecret) :
      (fun z => z.1.map (fun x => (x.1.original,x.2))) <$>
        runWallet keys (prepareView I schema chooseControlled pre p read wallet (honestPublicKey ∘ keys)) (fun _ => []) =
      (recordPrefix (publicPrefix I schema chooseControlled pre (honestPublicKey ∘ keys)) >>= fun z =>
        match z.1 with
        | none => pure none
        | some s => next s keys z.2) := by
    unfold prepareView
    rw [walletBind, walletMixed, bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨(_ | prepared),reads⟩
    · rfl
    · dsimp only [next]
      rw [walletBind, walletMixed, bind_map_left, map_bind]
      apply bind_congr
      intro nonce
      rw [walletBind, walletCopy, walletCopy_exact_from, bind_map_left, map_bind]
      have proj := congrArg (fun P => runWallet keys P (fun _ => []))
        (indexedTapePass_originalWallet (wallet prepared.walletState nonce))
      simp only [runWallet, simulateQ_map, StateT.run_map] at proj
      change (fun z => (z.1.1.1,z.2)) <$> runWallet keys
        (indexedTapePass (wallet prepared.walletState nonce) (Rewinding.fixedTape.empty, fun _ => none))
        (fun _ => []) = runWallet keys (wallet prepared.walletState nonce) (fun _ => []) at proj
      rw [← proj, bind_map_left]
      apply bind_congr
      rintro ⟨pass,logs⟩
      rw [walletBind, verifiedMixed, bind_map_left, map_bind]
      apply bind_congr
      intro obs
      rfl
  simp only [strip, prefixRecordedOriginal, map_bind, beforeNonce, recordPrefix, recordPrefixFrom_bind,
    recordPrefixFrom_coins, bind_map_left, bind_assoc]
  apply bind_congr
  intro keys
  unfold publicPrefix
  rw [recordPrefixFrom_bind, bind_assoc]
  apply bind_congr
  rintro ⟨controlledKeys, keyReads⟩
  cases registered : register (honestPublicKey ∘ keys) controlledKeys with
  | none => simp [recordPrefixFrom]
  | some registry =>
    simp only [recordPrefixFrom_bind, recordPrefixFrom_coins, bind_map_left, bind_assoc]
    apply bind_congr
    intro key
    apply bind_congr
    rintro ⟨⟨st, issued⟩, reads⟩
    simp only [recordPrefixFrom, simulateQ_pure, StateT.run_pure, pure_bind, next, map_bind,
      originalAfterNonce, Search.observationRead_frozen, bind_assoc]
    apply bind_congr
    intro nonce
    apply bind_congr
    rintro ⟨wire, logs⟩
    apply bind_congr
    rintro (_ | acc) <;> simp only [pure_bind, bind_assoc, map_pure, Option.map_some]

variable (tail : ByteArray → Option DeviceBindingTailBytes)

/-- Stop at the actual root read in `retainedRetries`, preserving the same
prepared replay view and its original-recorded prehistory until that point. -/
noncomputable def physicalRootedOriginal : OracleComp MixedPublicReads
    (Option ((Nonce × Search.RootedObservation G1 L limbs) × List PrefixHashRead)) := do
  let keys ← liftComp (sampleHonestKeys honest) MixedPublicReads
  Prod.fst <$> runWallet keys (do
    match ← prepareView I schema chooseControlled pre p read wallet (honestPublicKey ∘ keys) with
    | none => pure none
    | some (view, before) =>
      let obs := Search.originalObservation view.original
      let root ← simulateQ Search.verifierPort (Search.bindingRootRead tail obs)
      pure (some ((view.original.nonce, obs, root), before))) (fun _ => [])

/-- The native physical producer has the exact frozen prefix through the
retained root check, including the recorded adaptive reads. -/
theorem physicalRootedOriginal_exact :
    physicalRootedOriginal I schema chooseControlled pre wallet p read tail =
      (fun z => z.1.map (fun x => (x,z.2))) <$>
        rootedRecordedOriginal I schema chooseControlled pre p read wallet tail := by
  let finish : Option (Original schema I.PK Nonce G1 honest controlled × List PrefixHashRead) →
      OracleComp MixedPublicReads (Option ((Nonce × Search.RootedObservation G1 L limbs) × List PrefixHashRead))
    | none => pure none
    | some (original, before) => do
      let obs := Search.originalObservation original
      let root ← runReader (Search.bindingRootRead tail obs)
      pure (some ((original.nonce, obs, root), before))
  have physical : physicalRootedOriginal I schema chooseControlled pre wallet p read tail =
      ((do let keys ← liftComp (sampleHonestKeys honest) MixedPublicReads
           (fun z => z.1.map (fun x => (x.1.original,x.2))) <$>
             runWallet keys (prepareView I schema chooseControlled pre p read wallet (honestPublicKey ∘ keys))
               (fun _ => [])) >>= finish) := by
    simp only [physicalRootedOriginal, bind_assoc, walletBind, map_bind, bind_map_left]
    apply bind_congr
    intro keys
    apply bind_congr
    rintro ⟨_ | ⟨view, before⟩, logs⟩
    · rfl
    · rw [walletBind, verifiedMixed, bind_map_left, map_bind]
      apply bind_congr
      intro root
      rfl
  rw [physical, prepareView_recordedOriginal, bind_map_left]
  simp only [rootedRecordedOriginal, map_bind]
  apply bind_congr
  rintro ⟨_ | original, before⟩
  · rfl
  · simp only [map_bind, map_pure, Option.map_some, Search.originalObservation]

/-- Bound the physical producer's actual refusal to start retries because
registration or issuance queried its original SHAKE root before the nonce. -/
theorem physicalRootedOriginal_pin_le (reps qKeys qIssue qWallet qReader : Nat)
    (encode : Nonce → AnnexVerifierNonce) (encodeInj : Function.Injective encode)
    (hReader : KeepsRegisteredNonce read encode)
    (keyBound : ∀ keys, IsQueryBoundP (chooseControlled keys) prefixHashQuery qKeys)
    (issueBound : ∀ pk owners, IsQueryBoundP (pre pk owners) issuePrefixHashQuery qIssue)
    (walletBound : ∀ (s : BeforeNonce schema I.K G1 State honest controlled) n,
      IsQueryBoundP (runWallet s.secrets (wallet s.walletState n) (fun _ => [])) prefixHashQuery qWallet)
    (readBound : ∀ pk n wire, IsQueryBoundP (read p pk n wire) (fun _ => True) qReader)
    (ν : ℝ≥0∞) (point : ∀ n, Pr{let x ← $ᵗ Nonce}[x = n] ≤ ν) :
    Pr{let z ← runMixedPublic (physicalRootedOriginal I schema chooseControlled pre wallet p read tail) (fun _ => none)}[
      ∃ n obs root word reads, z = some ((n, obs, some root), reads) ∧
        PrefixHashRead.shakeRootAt reads root = some word] ≤
    (↑(qKeys + qIssue) : ℝ≥0∞) * ν + (↑(qWallet + qReader + 2) : ℝ≥0∞) *
      (((9 * (qKeys + qIssue) : Nat) : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let original := rootedRecordedOriginal I schema chooseControlled pre p read wallet tail
  let physical := physicalRootedOriginal I schema chooseControlled pre wallet p read tail
  have projection := physicalRootedOriginal_exact I schema chooseControlled pre wallet p read tail
  have law := runMixedPublic_map_law original physical (fun _ => none) (fun z => z.1.map (fun x => (x,z.2))) (by
    intro sha shake
    have eq := congrArg (fixedPublic sha shake) projection
    simp only [fixedPublic, fixedMixedShake, simulateQ_map] at eq ⊢
    rw [eq])
  rw [← law.prEvent_eq, prEvent_map]
  refine (prEvent_mono _ _ _ (fun z h => ?_)).trans
    (rootedRecordedOriginal_pin_le I schema chooseControlled pre p read wallet tail reps qKeys qIssue qWallet qReader
      encode encodeInj hReader keyBound issueBound walletBound readBound ν point)
  obtain ⟨n, obs, root, word, reads, packed, pinned⟩ := h
  obtain ⟨o, kept, ho⟩ := Option.map_eq_some_iff.mp packed
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ho
  exact ⟨n, obs, root, word, kept, pinned⟩

end DeviceBinding.AnonymousEnrollment.MultiUser
