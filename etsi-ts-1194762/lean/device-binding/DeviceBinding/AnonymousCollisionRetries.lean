-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousCollisionRetryRead
import DeviceBinding.AnonymousSearchTrials

/-! # Physical SHAKE retries on the retained anonymous original -/

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay Socket
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (baseCost)

variable {honest controlled L width limbs : Nat} {G1 PK Nonce State A : Type}

private def walletCoins : QueryImpl unifSpec (OracleComp (WalletClient honest)) :=
  fun n => (WalletClient honest).query (.inl (.inl n))

private theorem walletCoins_zero (P : ProbComp A) :
    IsQueryBoundP (simulateQ (walletCoins (honest := honest)) P) (fun q => baseCost Sum.isRight q = true) 0 := by
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q cont ih =>
    rw [simulateQ_bind, simulateQ_spec_query, ← Nat.zero_add 0]
    apply isQueryBoundP_bind (m := 0) _ (fun a _ => ih a)
    exact (isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost])

/-- A successful retry returns an actual proposed word different from the
original and an accepting observation at the original root. -/
theorem retries_returned (P : OracleComp (WalletClient honest) A)
    (accepted : A → Bool) (root : A → BindingDigest) (k : BindingDigest)
    (originalWord : Prefix128) (words : List Prefix128) (memo : IndexedMemo honest)
    (word : Prefix128) (a : A)
    (found : some (word,a) ∈ support (retries P accepted root k originalWord words memo)) :
    word ∈ words ∧ word ≠ originalWord ∧ accepted a = true ∧ root a = k := by
  induction words generalizing memo with
  | nil => simp [retries] at found
  | cons w rest ih =>
    simp only [retries] at found
    split at found
    · obtain ⟨mem,other,ok,same⟩ := ih _ found
      exact ⟨List.mem_cons_of_mem _ mem,other,ok,same⟩
    · rename_i other
      obtain ⟨⟨⟨candidate,log⟩,next⟩,_,result⟩ := (mem_support_bind_iff _ _ _).mp found
      split at result
      · rename_i ok
        simp only [support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at result
        obtain ⟨rfl,rfl⟩ := result
        exact ⟨List.mem_cons_self, other, by simpa using ok⟩
      · obtain ⟨mem,diff,ok,same⟩ := ih _ result
        exact ⟨List.mem_cons_of_mem _ mem,diff,ok,same⟩

/-- The selected wire supplies the serialized binding tail. The accepted digest
already came from the frozen reader's direct SHA query on its exact target
message. A further public SHA query computes the registered binding root. -/
def bindingRootRead (parseTail : ByteArray → Option DeviceBindingTailBytes) (obs : Observation G1 L limbs) :
    OracleComp VerifierReads (Option BindingDigest) :=
  match obs.accepted, parseTail obs.wire with
  | some acc, some tail => some <$> VerifierReads.query (.inl (bindingAddress acc.digest tail))
  | _, _ => pure none

/-- At fixed SHA the root uses exactly the accepted digest and the selected
parsed tail. At a canonical accepted view this is the registered selected-root
formula, given the deployment's byte parser correspondence. -/
theorem bindingRootRead_fixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (parseTail : ByteArray → Option DeviceBindingTailBytes) (obs : Observation G1 L limbs)
    (acc : RetainedAcceptance G1 L limbs) (tail : DeviceBindingTailBytes)
    (accepted : obs.accepted = some acc) (parsed : parseTail obs.wire = some tail) :
    fixedPublic sha shake (runReader (bindingRootRead parseTail obs)) =
      pure (some (sha (bindingAddress acc.digest tail))) := by
  simp [bindingRootRead, accepted, parsed, fixedPublic, fixedMixedShake, runReader, Signing.Table.fixed,
    Signing.ReplayAuxiliary.resolve]

/-- The selected-root correspondence uses the actual retained message and the
serialized native tail of the same selected output. -/
theorem bindingRootRead_selectedRoot {Tom Out : Type} {coreCount : Nat} {cfg : TransferConfig}
    [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
    {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
    (v : CanonicalFourSlot.PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
    (parsed : CanonicalFourSlot.ParsedBindingTail pg v) (out : Out)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (parseTail : ByteArray → Option DeviceBindingTailBytes) (obs : Observation G1 L limbs)
    (acc : RetainedAcceptance G1 L limbs) (accepted : obs.accepted = some acc)
    (message : acc.view.target.message = CanonicalFourSlot.innerMessage pg v out)
    (digest : acc.digest = sha acc.view.target.message)
    (tail : parseTail obs.wire = some (BindingTail.toBytes limbs cfg.reps (parsed.tail out))) :
    fixedPublic sha shake (runReader (bindingRootRead parseTail obs)) =
      pure (some (ShakeFork.selectedRoot pg v sha parsed out)) := by
  rw [bindingRootRead_fixed sha shake parseTail obs acc _ accepted tail, digest, message]
  rfl

abbrev RootedObservation (G1 : Type) (L limbs : Nat) := Observation G1 L limbs × Option BindingDigest

def rootedWallet (P : OracleComp (WalletClient honest) (Observation G1 L limbs))
    (parseTail : ByteArray → Option DeviceBindingTailBytes) :
    OracleComp (WalletClient honest) (RootedObservation G1 L limbs) := do
  let obs ← P
  Prod.mk obs <$> simulateQ verifierPort (bindingRootRead parseTail obs)

private theorem rootedWallet_signBudget (P : OracleComp (WalletClient honest) (Observation G1 L limbs))
    (parseTail : ByteArray → Option DeviceBindingTailBytes) (s : Nat)
    (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (rootedWallet P parseTail) (fun q => baseCost Sum.isRight q = true) s := by
  apply isQueryBoundP_bind (m := 0) budget
  intro obs _
  rw [isQueryBoundP_map_iff]
  exact verifier_zero _

variable {schema : Schema L width limbs}
variable (read : Mode1Reader PK Nonce G1 L limbs) (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (parseTail : ByteArray → Option DeviceBindingTailBytes)
variable (pinned : IndexedReplayView schema PK Nonce State G1 honest controlled → ByteArray → Bool)

/-- Start from the first-pass memo and observed original. If the reader accepted,
its tail parses and its root is permitted by the supplied prehistory mask, read
the original SHAKE word and sample T uniform replacement words. Run all T passes
under the evolving memo, then select the first passing changed word. Every pass uses
the same byte reader, public digest and root reads. The selected candidate keeps
the actual original root and word for sibling comparison. -/
noncomputable def retainedRetries (T : Nat) (view : IndexedReplayView schema PK Nonce State G1 honest controlled) :
    OracleComp (WalletClient honest) (Option (BindingDigest × Prefix128 × Prefix128 × RootedObservation G1 L limbs)) := do
  let orig := view.original
  match ← simulateQ verifierPort (bindingRootRead parseTail (originalObservation orig)) with
  | none => pure none
  | some k =>
    let address := ShakeProjection.address k
    if pinned view address then pure none else
      let originalWord ← (WalletClient honest).query (.inr (.inr address))
      let words ← simulateQ walletCoins ($ᵗ (Fin T → Prefix128))
      let observed := observedWallet (wallet view.walletState orig.nonce) read orig.profile orig.issuerKey orig.nonce
      let found ← completeTrials (rootedWallet observed parseTail)
        (fun z => z.1.accepted.isSome && z.2.isSome) (fun z => z.2.getD 0) k originalWord words view.memo
      pure (found.map fun z => (k,originalWord,z))

/-- Each returned candidate passed the same verifier, supplied a binding root
equal to the actual original root, and came from a changed SHAKE word. -/
theorem retainedRetries_returned (T : Nat) (view : IndexedReplayView schema PK Nonce State G1 honest controlled)
    (k : BindingDigest) (prior word : Prefix128) (candidate : RootedObservation G1 L limbs)
    (found : some (k,prior,word,candidate) ∈ support (retainedRetries read wallet parseTail pinned T view)) :
    pinned view (ShakeProjection.address k) = false ∧ word ≠ prior ∧
      candidate.1.accepted.isSome = true ∧ candidate.2 = some k := by
  simp only [retainedRetries, mem_support_bind_iff] at found
  obtain ⟨observedRoot,_,branch⟩ := found
  cases observedRoot with
  | none => simp at branch
  | some origRoot =>
    dsimp only at branch
    split at branch
    · simp at branch
    · rename_i unpinned
      simp only [mem_support_bind_iff] at branch
      obtain ⟨originalWord,_,words,_,result,actual,packed⟩ := branch
      cases result with
      | none => simp at packed
      | some z =>
        obtain ⟨w,obs⟩ := z
        simp only [Option.map_some, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at packed
        obtain ⟨rfl,rfl,rfl,rfl⟩ := packed
        obtain ⟨_,different,ok,same⟩ := completeTrials_returned _ _ _ _ _ _ _ _ _ actual
        obtain ⟨accepts,hasRoot⟩ := Bool.and_eq_true_iff.mp ok
        refine ⟨by simpa using unpinned,different,accepts,?_⟩
        cases h : candidate.2 with
        | none => simp [h] at hasRoot
        | some digest => simpa [h] using congrArg some same

/-- All honest handles share the T*s budget, including refused calls. Reading
the roots and original word, drawing trial words, and reading the verifier cost
zero physical signatures. -/
theorem retainedRetries_signBudget (T s : Nat)
    (budget : ∀ st nonce, IsQueryBoundP (wallet st nonce) (fun q => baseCost Sum.isRight q = true) s)
    (view : IndexedReplayView schema PK Nonce State G1 honest controlled) :
    IsQueryBoundP (retainedRetries read wallet parseTail pinned T view)
      (fun q => baseCost Sum.isRight q = true) (T * s) := by
  unfold retainedRetries
  dsimp only
  rw [← Nat.zero_add (T*s)]
  apply isQueryBoundP_bind (verifier_zero _)
  rintro (_ | k) _
  · exact isQueryBoundP_pure _ _ _
  · dsimp only
    split
    · exact isQueryBoundP_pure _ _ _
    · rw [← Nat.zero_add (T*s)]
      apply isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 0).2 (by simp [baseCost]))
      intro word _
      rw [← Nat.zero_add (T*s)]
      apply isQueryBoundP_bind (walletCoins_zero _)
      intro words _
      apply isQueryBoundP_bind (m := 0) _ (fun _ _ => isQueryBoundP_pure _ _ _)
      have bound := rootedWallet_signBudget
        (observedWallet (wallet view.walletState view.original.nonce) read view.original.profile
          view.original.issuerKey view.original.nonce) parseTail s
        (observedWallet_signBudget _ _ _ _ _ s (budget _ _))
      exact completeTrials_signBudget _ _ _ k word words view.memo s bound

variable [SampleableType Nonce] (I : Issuer BLSScalar G1 L) (schema : Schema L width limbs)
variable (profile : Profile) (reader : Mode1Reader I.PK Nonce G1 L limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (pin : IndexedReplayView schema I.PK Nonce State G1 honest controlled → ByteArray → Bool)

/-- The same restricted physical experiment, with its continuation instantiated
by the concrete bounded retry loop. -/
noncomputable def runRetainedRetries (T : Nat) :=
  runIndexedReplay I schema profile reader chooseControlled pre wallet (retainedRetries reader wallet parseTail pin T)

/-- Every returned sibling is accompanied by the actual retained original;
its entire original marginal has the frozen distribution even on abort. -/
theorem runRetainedRetries_originalLaw (T : Nat) :
    (Option.map (fun z => z.1.original) <$>
      runRetainedRetries wallet parseTail I schema profile reader chooseControlled pre pin T) =ᵈ
      runOriginal I schema profile reader chooseControlled pre wallet :=
  runIndexedReplay_originalLaw I schema profile reader chooseControlled pre wallet
    (retainedRetries reader wallet parseTail pin T)

/-- The wire and accepted observation used to choose the retry root have
exactly their joint law in the frozen game. -/
theorem runRetainedRetries_observationLaw (T : Nat) :
    (Option.map (fun z => originalObservation z.1.original) <$>
      runRetainedRetries wallet parseTail I schema profile reader chooseControlled pre pin T) =ᵈ
      (Option.map originalObservation <$> runOriginal I schema profile reader chooseControlled pre wallet) := by
  have law := (runRetainedRetries_originalLaw wallet parseTail I schema profile reader chooseControlled pre pin T).map
    (Option.map originalObservation)
  simpa only [Functor.map_map, Option.map_map, Function.comp_def] using law

/-- For T physical trials of a wallet with at most s signing requests each,
the unconditional probability of any replay-only point collision on the original
accepted message, digest and K is at most T*s*2/(n-9). -/
theorem runRetainedRetries_collision (T s : Nat)
    (budget : ∀ st nonce, IsQueryBoundP (wallet st nonce) (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let out ← runRetainedRetries wallet parseTail I schema profile reader chooseControlled pre pin T}[
      RetainedReplayPoint IndexedReplayView.original out] ≤ (T*s : Nat) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) :=
  runIndexedReplay_collision _ _ _ _ _ _ _ _ (T*s) (retainedRetries_signBudget reader wallet parseTail pin T s budget)

end DeviceBinding.AnonymousEnrollment.Search
