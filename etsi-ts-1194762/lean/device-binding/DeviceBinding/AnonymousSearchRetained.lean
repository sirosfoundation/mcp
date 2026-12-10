-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchTransport
import DeviceBinding.AnonymousProducerOriginal
import DeviceBinding.AnonymousProducerGame

namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.ShakeFork Signing.ReplayAuxiliary
open MultiUser (PublicPrefix)
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024
variable {honest controlled L width limbs : Nat} {A State Nonce G1 PK : Type}
variable {schema : Schema L width limbs}

private theorem resolveReader (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (R : OracleComp VerifierReads A) :
    simulateQ (resolve (answersAt sha shake)) (simulateQ (verifierPort (honest := honest)) R) =
      pure (evalVerifierReads sha shake R) := by
  induction R using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    cases q with
    | inl k => simpa [evalVerifierReads, verifierPort, resolve, answersAt] using ih (sha k)
    | inr k => simpa [evalVerifierReads, verifierPort, resolve, answersAt] using ih (shake k)

private def walletDraw : QueryImpl unifSpec (OracleComp (WalletClient honest)) :=
  fun n => (WalletClient honest).query (.inl (.inl n))

private theorem resolveDraw (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (coins : ProbComp A) :
    simulateQ (resolve (answersAt sha shake)) (simulateQ (walletDraw (honest := honest)) coins) =
      liftComp coins (IndexedPhysical honest) := by
  induction coins using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind, liftComp_bind, simulateQ_spec_query, walletDraw, resolve, liftComp_query] at ih ⊢
    exact bind_congr ih

private theorem fixedDraw (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (draw : ProbComp A) (logs : Logs honest) :
    (simulateQ (fixedSigner keys sha) (liftComp draw (IndexedPhysical honest))).run logs =
      (fun a => (a,logs)) <$> draw := by
  induction draw using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n cont ih =>
    simp only [liftComp_bind, liftComp_liftM_query, simulateQ_bind, StateT.run_bind, map_bind]
    change (StateT.lift (liftM (unifSpec.query n)) : StateT (Logs honest) ProbComp _).run logs >>= _ = _
    rw [StateT.run_lift, bind_assoc]
    exact bind_congr fun v => ih v

private abbrev View (schema : Schema L width limbs) (PK Nonce State G1 : Type) (honest controlled : Nat) :=
  IndexedReplayView schema PK Nonce State G1 honest controlled

private def scoredRoot (z : RootedObservation G1 L limbs) := z.1.accepted.isSome && z.2.isSome
private def selected (z : RootedObservation G1 L limbs) := z.2.getD 0

/-- At fixed public functions, open the exact public producer callback on its
retained view, including its late draw, physical original word and all passes. -/
theorem retainedRetries_fixed (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (read : Mode1Reader PK Nonce G1 L limbs) (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (tail : ByteArray → Option DeviceBindingTailBytes) (reads : List PrefixHashRead) (T : Nat)
    (v : View schema PK Nonce State G1 honest controlled) :
    let pin := fun (_ : View schema PK Nonce State G1 honest controlled) a => (PrefixHashRead.shakeAt a reads).isSome
    let obs := originalObservation v.original
    let optRoot := evalVerifierReads sha shake (bindingRootRead tail obs)
    let prog := rootedWallet (observedWallet (wallet v.walletState v.original.nonce) read v.original.profile
      v.original.issuerKey v.original.nonce) tail
    simulateQ (resolve (answersAt sha shake)) (retainedRetries read wallet tail pin T v) =
      (match optRoot with
      | none => pure none
      | some k =>
        if (PrefixHashRead.shakeRootAt reads k).isSome then pure none else do
          let word := shake (ShakeProjection.address k)
          let xs ← liftComp ($ᵗ (Fin T → Prefix128)) (IndexedPhysical honest)
          let found ← simulateQ (resolve (answersAt sha shake)) (completeTrials prog scoredRoot selected k word xs v.memo)
          pure (found.map fun z => (k,word,z))) := by
  intro pin obs optRoot prog
  unfold retainedRetries
  simp only [simulateQ_bind, resolveReader, pure_bind]
  cases hr : optRoot with
  | none =>
    change evalVerifierReads sha shake (bindingRootRead tail (originalObservation v.original)) = none at hr
    simp only [hr, simulateQ_pure]
  | some k =>
    change evalVerifierReads sha shake (bindingRootRead tail (originalObservation v.original)) = some k at hr
    simp only [hr]
    by_cases h : (PrefixHashRead.shakeRootAt reads k).isSome
    · simp [PrefixHashRead.shakeRootAt] at h
      simp [pin, PrefixHashRead.shakeRootAt, h]
    · have h' : (PrefixHashRead.shakeAt (ShakeProjection.address k) reads).isSome = false :=
        Bool.eq_false_iff.mpr h
      simp only [pin, PrefixHashRead.shakeRootAt, h', Bool.false_eq_true, ↓reduceIte, simulateQ_bind,
        simulateQ_spec_query, resolve, answersAt, pure_bind, simulateQ_pure]
      change (simulateQ (resolve (answersAt sha shake)) (simulateQ walletDraw ($ᵗ (Fin T → Prefix128))) >>= _) = _
      rw [resolveDraw]
      rfl
private def finishPass (prog : OracleComp (WalletClient honest) A) (accepted : A → Bool)
    (root : A → BindingDigest) (prior : BindingDigest → Option Prefix128)
    (a : A) (memo : IndexedMemo honest) {T : Nat} (xs : Fin T → Prefix128) :
    OracleComp (WalletClient honest) (A × Option (Prefix128 × A)) := do
  if accepted a && (prior (root a)).isNone then
    let word ← (WalletClient honest).query (.inr (.inr (ShakeProjection.address (root a))))
    Prod.mk a <$> completeTrials prog accepted root (root a) word xs memo
  else pure (a,none)

def eligible (reads : List PrefixHashRead) (z : RootedObservation G1 L limbs) :=
  scoredRoot z && (PrefixHashRead.shakeRootAt reads (selected z)).isNone

/-- Observe the exact attack-independent miss of the producer's retry stage.
The root read at scoring uses the same verifier port and retained wire. -/
noncomputable def scoreRetained (read : Mode1Reader PK Nonce G1 L limbs)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (tail : ByteArray → Option DeviceBindingTailBytes) (reads : List PrefixHashRead) (T : Nat)
    (v : View schema PK Nonce State G1 honest controlled) : OracleComp (WalletClient honest) Bool := do
  let pin := fun (_ : View schema PK Nonce State G1 honest controlled) addr => (PrefixHashRead.shakeAt addr reads).isSome
  let found ← retainedRetries read wallet tail pin T v
  let obs := originalObservation v.original
  let k ← simulateQ verifierPort (bindingRootRead tail obs)
  pure (eligible reads (obs,k) && found.isNone)

private theorem score_after (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (read : Mode1Reader PK Nonce G1 L limbs)
    (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
    (tail : ByteArray → Option DeviceBindingTailBytes) (reads : List PrefixHashRead) (T : Nat)
    (v : View schema PK Nonce State G1 honest controlled) (logs : Logs honest) :
    let obs := originalObservation v.original
    let k := evalVerifierReads sha shake (bindingRootRead tail obs)
    let prog := rootedWallet (observedWallet (wallet v.walletState v.original.nonce) read v.original.profile
      v.original.issuerKey v.original.nonce) tail
    (Prod.fst <$> fixedPublic sha shake (runWallet keys (scoreRetained read wallet tail reads T v) logs)) =ᵈ
      (do let xs ← $ᵗ (Fin T → Prefix128)
          (fun z : (RootedObservation G1 L limbs × Option (Prefix128 × RootedObservation G1 L limbs)) × Logs honest => missed (eligible reads) z.1) <$> fixedPublic sha shake (runWallet keys
            (finishPass prog scoredRoot selected (PrefixHashRead.shakeRootAt reads) (obs,k) v.memo xs) logs)) := by
  intro obs optRoot prog
  simp only [runWallet_fixed, scoreRetained, simulateQ_bind, resolveReader, pure_bind, simulateQ_pure,
    retainedRetries_fixed]
  cases hr : optRoot with
  | none =>
    change evalVerifierReads sha shake (bindingRootRead tail (originalObservation v.original)) = none at hr
    simp only [hr, finishPass, selected, scoredRoot, Option.isSome_none, Bool.and_false,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte, simulateQ_pure, StateT.run_pure, pure_bind,
      map_pure, missed, eligible, obs]
    exact (OracleComp.EvalDistEq.bind_const _ _).symm
  | some k =>
    change evalVerifierReads sha shake (bindingRootRead tail (originalObservation v.original)) = some k at hr
    have accepted : obs.accepted.isSome = true := by
      by_contra no
      have reject : obs.accepted = none := by simpa using no
      change evalVerifierReads sha shake (bindingRootRead tail obs) = some k at hr
      simp [bindingRootRead, reject, evalVerifierReads] at hr
    by_cases pin : (PrefixHashRead.shakeRootAt reads k).isSome = true
    · have hnone : (PrefixHashRead.shakeRootAt reads k).isNone = false := by cases e : PrefixHashRead.shakeRootAt reads k <;> simp_all
      simp only [hr, pin, ↓reduceIte, finishPass, selected, scoredRoot, Option.isSome_some,
        Bool.and_true, Option.getD_some, hnone, Bool.and_false, Bool.false_eq_true,
        simulateQ_pure, pure_bind, StateT.run_pure, map_pure, missed, eligible, obs]
      exact (OracleComp.EvalDistEq.bind_const _ _).symm
    · have fresh : PrefixHashRead.shakeRootAt reads k = none := by simpa using pin
      change (originalObservation v.original).accepted.isSome = true at accepted
      simp only [hr, fresh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_assoc,
        pure_bind, simulateQ_bind, StateT.run_bind, fixedDraw, bind_map_left, map_bind, finishPass,
        selected, scoredRoot, Option.isSome_some, Bool.and_true, Option.getD_some, Option.isNone_none,
        obs, accepted, Bool.true_and, simulateQ_spec_query, resolve, answersAt, simulateQ_map,
        StateT.run_map, Functor.map_map, simulateQ_pure, StateT.run_pure, missed, eligible, map_pure,
        Option.isNone_map]
      apply OracleComp.EvalDistEq.bind_congr_of_support
      intro xs _
      rw [map_eq_bind_pure_comp]
      rfl

private theorem publicMap {B : Type} (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (P : OracleComp MixedPublicReads A) (f : A → B) :
    fixedPublic sha shake (f <$> P) = f <$> fixedPublic sha shake P := by
  simp only [fixedPublic, fixedMixedShake, simulateQ_map]

private theorem publicCoins (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128)
    (draw : ProbComp A) : fixedPublic sha shake (liftComp draw MixedPublicReads) = draw := by
  induction draw using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind, fixedPublic_bind]
    exact bind_congr ih

private theorem fixedReader (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (R : OracleComp VerifierReads A) :
    fixedPublic sha shake (runReader R) = pure (evalVerifierReads sha shake R) := by
  induction R using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    cases q with
    | inl k => simpa [runReader, fixedPublic, fixedMixedShake, evalVerifierReads, resolve, Signing.Table.fixed] using ih (sha k)
    | inr k => simpa [runReader, fixedPublic, fixedMixedShake, evalVerifierReads, resolve] using ih (shake k)

private theorem walletPass_reader (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (shake : ByteArray → Prefix128) (P : OracleComp (WalletClient honest) ByteArray)
    (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile) (pk : PK) (n : Nonce)
    (tail : ByteArray → Option DeviceBindingTailBytes) (memo : IndexedMemo honest) (logs : Logs honest) :
    fixedPublic sha shake (runWallet keys (indexedTapePass (rootedWallet (observedWallet P read p pk n) tail) memo) logs) =
      (fun z => (((evalVerifierReads sha shake (rootedRead read p pk n tail z.1.1.1), z.1.1.2),z.1.2),z.2)) <$>
        fixedPublic sha shake (runWallet keys (indexedTapePass P memo) logs) := by
  simp only [runWallet_fixed, rootedWallet_sameMemo, simulateQ_map, StateT.run_map]

private noncomputable def publicNonce [SampleableType Nonce] (v : Option A) : ProbComp (Option (A × Nonce)) :=
  match v with
  | none => pure none
  | some a => (fun n => some (a,n)) <$> ($ᵗ Nonce)

variable [SampleableType Nonce] (I : Issuer BLSScalar G1 L) (S : Schema L width limbs)
variable (chooseControlled : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L G1) State)
variable (p : Profile) (read : Mode1Reader I.PK Nonce G1 L limbs)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray)
variable (tail : ByteArray → Option DeviceBindingTailBytes)

/-- Run the public producer's actual preparation and retained retry callback,
then score an eligible original whose callback produced no sibling. -/
noncomputable def producerSearch (T : Nat) (pub : Fin honest → PublicKey) : OracleComp (WalletClient honest) Bool := do
  match ← MultiUser.prepareView I S chooseControlled pre p read wallet pub with
  | none => pure false
  | some (v,reads) => scoreRetained read wallet tail reads T v

private noncomputable def publicSearch (keys : Fin honest → EnrollmentSecret) (T : Nat) :
    OracleComp MixedPublicReads Bool :=
  recordedSearch (MultiUser.publicPrefix I S chooseControlled pre (honestPublicKey ∘ keys))
    (publicNonce (Nonce := Nonce)) (fun _ => keys)
    (fun s => rootedWallet (observedWallet (wallet s.1.walletState s.2) read p s.1.issuerKey s.2) tail)
    (fun _ => scoredRoot) (fun _ => selected) T (fun _ _ => [])

private theorem fixedPure (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) (a : A) :
    fixedPublic sha shake (pure a) = pure a := rfl

private theorem walletPure (keys : Fin honest → EnrollmentSecret) (a : A) (logs : Logs honest) :
    runWallet keys (pure a) logs = pure (a,logs) := rfl

private theorem splitPass (P : OracleComp (WalletClient honest) A) (check : A → Bool) (root : A → BindingDigest)
    (prior : BindingDigest → Option Prefix128) {T : Nat} (xs : Fin T → Prefix128) :
    originalAndTrials P check root prior xs = (indexedTapePass P (fixedTape.empty,fun _ => none) >>= fun z =>
      finishPass P check root prior z.1.1 z.2 xs) := rfl

private theorem producer_fixed (keys : Fin honest → EnrollmentSecret) (T : Nat)
    (sha : ByteArray → BindingDigest) (shake : ByteArray → Prefix128) :
    fixedPublic sha shake (Prod.fst <$> runWallet keys
      (producerSearch I S chooseControlled pre p read wallet tail T (honestPublicKey ∘ keys)) (fun _ => [])) =ᵈ
      fixedPublic sha shake (publicSearch I S chooseControlled pre p read wallet tail keys T) := by
  unfold producerSearch MultiUser.prepareView publicSearch recordedSearch
  simp only [bind_assoc, MultiUser.walletBind, MultiUser.walletMixed, bind_map_left, map_bind, fixedPublic_bind]
  apply OracleComp.EvalDistEq.bind_congr_of_support
  rintro ⟨(_|v),reads⟩ _
  · simp [publicNonce, fixedPublic, fixedMixedShake, runWallet]
  · simp only [MultiUser.walletBind, MultiUser.walletMixed, bind_map_left, fixedPublic_bind, bind_assoc, publicCoins, publicNonce]
    apply OracleComp.EvalDistEq.bind_congr_of_support
    intro nonce _
    simp only [MultiUser.walletCopy, MultiUser.walletCopy_exact_from, MultiUser.verifiedMixed, publicMap,
      bind_map_left, fixedReader, map_pure, pure_bind, walletPure, fixedPure,
      splitPass, MultiUser.walletBind, fixedPublic_bind, bind_assoc, walletPass_reader]
    refine EvalDistEq.trans ?_ (OracleComp.EvalDistEq.bind_bind_swap _ _ _).symm
    apply OracleComp.EvalDistEq.bind_congr_of_support
    rintro ⟨⟨⟨wire,logical⟩,memo⟩,logs⟩ _
    let obs := evalVerifierReads sha shake (observationRead read p v.issuerKey nonce wire)
    have pair : evalVerifierReads sha shake (rootedRead read p v.issuerKey nonce tail wire) =
        (obs,evalVerifierReads sha shake (bindingRootRead tail obs)) := by
      simp only [rootedRead, evalVerifierReads, simulateQ_bind, simulateQ_map]
      rfl
    simp only [pair]
    refine (score_after keys sha shake read wallet tail reads T _ logs).trans ?_
    apply OracleComp.EvalDistEq.bind_congr_of_support
    intro xs _
    rw [map_eq_bind_pure_comp]
    rfl

/-- The scored projection immediately before pair readback. The producer
receives only public keys. The challenger samples the honest keys, supplies
the indexed signers and observes the score over its two lazy public tables. -/
noncomputable def producerSearchGame (T : Nat) : OracleComp MixedPublicReads Bool := do
  let keys ← liftComp (sampleHonestKeys honest) MixedPublicReads
  Prod.fst <$> runWallet keys (producerSearch I S chooseControlled pre p read wallet tail T (honestPublicKey ∘ keys))
    (fun _ => [])

/-- Eligible failures of the actual public preparation and retained retry
callback satisfy the search bound. The callback draws its words after the
original and starts the T physical replays from that original’s very memo. -/
theorem producerSearch_miss (qWallet qReader h T : Nat)
    (walletBound : ∀ st n, IsQueryBoundP (wallet st n) asksShake qWallet)
    (readerBound : ∀ pk n wire, IsQueryBoundP (read p pk n wire) (fun t => Sum.isRight t = true) qReader)
    (initial : Cache) :
    Pr{let z ← runMixedPublic (producerSearchGame I S chooseControlled pre p read wallet tail T) initial}[z = true] ≤
      (((qWallet+qReader+1) * (1+h) : Nat) : ENNReal) / (Fintype.card Prefix128 : Nat) +
        searchTail (Fintype.card Prefix128) h T := by
  rw [producerSearchGame, MultiUser.frozenSample_bind]
  apply prEvent_bind_le_of_forall_le
  intro keys
  have law := mixed_fixed_law _ _ initial (producer_fixed I S chooseControlled pre p read wallet tail keys T)
  rw [law.prEvent_eq (· = true)]
  apply recordedSearch_miss
  rintro ⟨s,n⟩
  exact rootedWallet_shakeBudget _ _ _ _ _ _ _ _ (walletBound _ _) (readerBound _ _)

end DeviceBinding.AnonymousEnrollment.Search
