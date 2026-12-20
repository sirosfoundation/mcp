-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedRawChallenge
import DeviceBinding.SigningMixedLive
import VCVio.OracleComp.SimSemantics.StateT.StateSeparating

/-! # Reconstructing raw tuple replies through the typed native oracle

The compiler forwards scalar and signing queries. At the device port it obtains
one typed native answer and combines it with an independent uniform discarded
coordinate, cached by the same logical key.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec Star Socket

set_option exponentiation.threshold 1024

variable {ScalarKey H Root Ix Word F Msg Device Pad Out A : Type}

abbrev RawTupleWithSigner (ScalarKey H Root Ix Word F Msg : Type) :=
  TupleSpec H Root Ix Word + ((ScalarKey →ₒ Nat) + (Msg →ₒ Option (Signature F)))

def isRawTuplePublic {H ScalarKey Msg : Type} : (ℕ ⊕ H) ⊕ (ScalarKey ⊕ Msg) → Bool
  | .inl (.inr _) | .inr (.inl _) => true
  | _ => false

def isRawTupleSigning {H ScalarKey Msg : Type} : (ℕ ⊕ H) ⊕ (ScalarKey ⊕ Msg) → Bool
  | .inr (.inr _) => true
  | _ => false

abbrev PaddingCache (H Pad : Type) := H → Option Pad

private def nativeTupleLiftCoins (P : ProbComp A) :
    OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg) A :=
  simulateQ (fun n => (NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inl (.inl n)))) P

private theorem nativeTupleLiftCoins_zero (P : ProbComp A)
    (count : (NativeMixedWithSigner ScalarKey H Device F Msg).Domain → Prop) [DecidablePred count]
    (h : ∀ n, ¬ count (.inl (.inl (.inl n)))) :
    IsQueryBoundP (nativeTupleLiftCoins (F := F) (Device := Device) P) count 0 := by
  refine IsQueryBoundP.simulateQ_of_step (isQueryBoundP_false P 0) (fun _ hf => hf.elim) (fun n _ => ?_)
  exact (isQueryBoundP_query_iff _ _ 0).2 (fun hc => (h n hc).elim)

/-- The extra coordinate is drawn once per logical key. Repeated raw requests use
both the same cached padding and the same typed native oracle cell. -/
noncomputable def restoreRawTupleImpl [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad) :
    QueryImpl (RawTupleWithSigner ScalarKey H Root Ix Word F Msg)
      (StateT (PaddingCache H Pad) (OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg)))
  | .inl (.inl n) => StateT.lift ((NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inl (.inl n))))
  | .inl (.inr key) => fun cached => do
      let answer ← (NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inr key))
      match cached key with
      | some pad => pure (e.symm (answer, pad), cached)
      | none =>
        let pad ← nativeTupleLiftCoins ($ᵗ Pad)
        pure (e.symm (answer, pad), Function.update cached key (some pad))
  | .inr (.inl key) => StateT.lift ((NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inl (.inr key))))
  | .inr (.inr msg) => StateT.lift ((NativeMixedWithSigner ScalarKey H Device F Msg).query (.inr msg))

/-- Compile a raw-tuple adversary to the ordinary live typed native interface. -/
noncomputable def restoreRawTuple [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out) :
    OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg) Out :=
  (simulateQ (restoreRawTupleImpl e) P).run' (fun _ => none)

private def restoredAddress (t : (ℕ ⊕ H) ⊕ (ScalarKey ⊕ Msg)) : ((ℕ ⊕ ScalarKey) ⊕ H) ⊕ Msg :=
  match t with
  | .inl (.inl n) => .inl (.inl (.inl n))
  | .inl (.inr k) => .inl (.inr k)
  | .inr (.inl k) => .inl (.inl (.inr k))
  | .inr (.inr m) => .inr m

private theorem restoreRawTuple_bound [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (count : (NativeMixedWithSigner ScalarKey H Device F Msg).Domain → Prop) [DecidablePred count]
    (hcoin : ∀ n, ¬ count (.inl (.inl (.inl n)))) (q : ℕ)
    (h : IsQueryBoundP P (fun t => count (restoredAddress t)) q) :
    IsQueryBoundP (restoreRawTuple e P) count q := by
  rw [restoreRawTuple, StateT.run'_eq, isQueryBoundP_map_iff]
  apply IsQueryBoundP.simulateQ_run_StateT_of_step h
  intro t cache
  have hQuery (t' : (NativeMixedWithSigner ScalarKey H Device F Msg).Domain) :
      IsQueryBoundP ((NativeMixedWithSigner ScalarKey H Device F Msg).query t' :
        OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg) _) count (if count t' then 1 else 0) :=
    (isQueryBoundP_query_iff _ _ _).mpr (fun ht => by simp [ht])
  rcases t with (n | key) | (key | msg)
  · simp only [restoreRawTupleImpl, restoredAddress, StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) (hQuery _) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [restoreRawTupleImpl, restoredAddress]
    change IsQueryBoundP (_ >>= _) _ _
    refine isQueryBoundP_bind (m := 0) (hQuery _) (fun _ _ => ?_)
    cases hc : cache key with
    | some pad => simp
    | none =>
      exact isQueryBoundP_bind (m := 0) (nativeTupleLiftCoins_zero _ _ hcoin)
        (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [restoreRawTupleImpl, restoredAddress, StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) (hQuery _) (fun _ _ => isQueryBoundP_pure _ _ 0)
  · simp only [restoreRawTupleImpl, restoredAddress, StateT.run_lift]
    exact isQueryBoundP_bind (m := 0) (hQuery _) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- No additional public queries are spent reconstructing discarded coordinates. -/
theorem restoreRawTuple_publicBudget [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (q : ℕ) (h : IsQueryBoundP P (fun t => isRawTuplePublic t = true) q) :
    IsQueryBoundP (restoreRawTuple e P) (fun t => isSignedNativeMixedQuery t = true) q := by
  apply restoreRawTuple_bound e P _ (fun n h => by cases h) q
  refine (isQueryBoundP_congr_pred (fun t => ?_)).mpr h
  rcases t with (n | k) | (k | m) <;> rfl

/-- Independently bounded root and scalar ports give the sum bound on public queries. -/
theorem restoreRawTuple_publicBudget_add [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (roots scalars : ℕ)
    (hr : IsQueryBoundP P (· matches .inl (.inr _)) roots)
    (hs : IsQueryBoundP P (· matches .inr (.inl _)) scalars) :
    IsQueryBoundP (restoreRawTuple e P) (fun t => isSignedNativeMixedQuery t = true) (roots + scalars) := by
  apply restoreRawTuple_publicBudget e P
  exact IsQueryBoundP.of_imp (fun t h => by rcases t with (n | k) | (k | m) <;> simp_all [isRawTuplePublic])
    (hr.or hs)

/-- No additional signing calls are spent reconstructing discarded coordinates. -/
theorem restoreRawTuple_signingBudget [DecidableEq H] [SampleableType Pad]
    (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (per : ℕ) (h : IsQueryBoundP P (fun t => isRawTupleSigning t = true) per) :
    IsQueryBoundP (restoreRawTuple e P) (fun t => t.isRight = true) per := by
  apply restoreRawTuple_bound e P _ (fun n h => by cases h) per
  refine (isQueryBoundP_congr_pred (fun t => ?_)).mpr h
  rcases t with (n | k) | (k | m) <;> rfl

/-- Separate the raw root and retained typed coordinates from the discarded bits. -/
def rawDeviceTupleEquiv (p : Profile) (limbs reps bits : ℕ) (h : bits ≤ 384) :
    RawDeviceAnswer limbs reps ≃ DeviceAnswer p limbs reps bits × DiscardedDeviceBits p limbs reps bits :=
  (Equiv.prodCongr (Equiv.refl BindingDigest) (deviceDerivationEquiv p limbs reps bits h)).trans
    (Equiv.prodAssoc BindingDigest (ChallengeWords p limbs reps bits) (DiscardedDeviceBits p limbs reps bits)).symm

@[simp] theorem rawDeviceTupleEquiv_fst (p : Profile) (limbs reps bits : ℕ) (h : bits ≤ 384)
    (a : RawDeviceAnswer limbs reps) :
    (rawDeviceTupleEquiv p limbs reps bits h a).1 = projectDeviceTuple p limbs reps bits h a := rfl

/-- The complementary coordinates have their own uniform sampler. -/
@[instance_reducible] noncomputable def sampleableDiscardedDeviceBits (p : Profile) (limbs reps bits : ℕ) (h : bits ≤ 384) :
    SampleableType (DiscardedDeviceBits p limbs reps bits) :=
  letI : Nonempty (DiscardedDeviceBits p limbs reps bits) := ⟨(rawDeviceTupleEquiv p limbs reps bits h (0, fun _ => 0)).2⟩
  SampleableType.ofFintype _

section Fixed

variable [DecidableEq ScalarKey] [DecidableEq H] [SampleableType Device] [SampleableType Pad]
variable [SampleableType (Root × (Ix → Word))]

/-- Read a raw tuple prover with the ordinary native port order. -/
def reorderRawTupleImpl : QueryImpl (RawTupleWithSigner ScalarKey H Root Ix Word F Msg)
    (OracleComp (NativeMixedWithSigner ScalarKey H (Root × (Ix → Word)) F Msg))
  | .inl (.inl n) => (NativeMixedWithSigner ScalarKey H (Root × (Ix → Word)) F Msg).query (.inl (.inl (.inl n)))
  | .inl (.inr key) => (NativeMixedWithSigner ScalarKey H (Root × (Ix → Word)) F Msg).query (.inl (.inr key))
  | .inr (.inl key) => (NativeMixedWithSigner ScalarKey H (Root × (Ix → Word)) F Msg).query (.inl (.inl (.inr key)))
  | .inr (.inr msg) => (NativeMixedWithSigner ScalarKey H (Root × (Ix → Word)) F Msg).query (.inr msg)

/-- Direct raw native endpoint with only the native query tags reordered. -/
def reorderRawTuple (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out) :
    OracleComp (NativeMixedWithSigner ScalarKey H (Root × (Ix → Word)) F Msg) Out :=
  simulateQ reorderRawTupleImpl P

private abbrev FixedNativeState (ScalarKey H Device F Msg : Type) :=
  PassLog F Msg × NativeMixedCache ScalarKey H Device

/-- State of the native random oracles with a fixed table for chronological signer queries. -/
private noncomputable def fixedNativeRuntime
    (tab : Nat × Msg → Option (Signature F)) : QueryImpl (NativeMixedWithSigner ScalarKey H Device F Msg)
      (StateT (FixedNativeState ScalarKey H Device F Msg) ProbComp)
  | .inl t => fun st => (fun r => (r.1, st.1, r.2)) <$> (nativeMixedImpl t).run st.2
  | .inr msg => fun st => let v := tab (st.1.1, msg); pure (v, advanceLog st.1 msg v, st.2)

@[simp] private theorem frame_prod_reshape {σ τ α : Type} (s : σ × τ) (z : (α × σ) × τ) :
    (QueryImpl.Stateful.Frame.prod σ τ).linkReshape s z = (z.1.1, z.1.2, z.2) := rfl

private theorem fixedNativeRuntime_link (tab : Nat × Msg → Option (Signature F)) :
    fixedNativeRuntime (ScalarKey := ScalarKey) (H := H) (Device := Device) tab =
      QueryImpl.Stateful.link (fixedNativeSignerImpl tab) nativeMixedImpl := by
  funext t st
  cases t with
  | inl t =>
    obtain ⟨log, cache⟩ := st
    change (fun r => (r.1, log, r.2)) <$> (nativeMixedImpl t).run cache = _
    change _ = (QueryImpl.Stateful.link (fixedNativeSignerImpl tab) nativeMixedImpl (.inl t)).run (log, cache)
    rw [QueryImpl.Stateful.link_impl_apply_run]
    simp only [fixedNativeSignerImpl, StateT.run_lift, bind_pure_comp, simulateQ_map, simulateQ_spec_query,
      StateT.run_map, Functor.map_map, frame_prod_reshape]
    rfl
  | inr msg =>
    obtain ⟨log, cache⟩ := st
    change pure (tab (log.1, msg), advanceLog log msg (tab (log.1, msg)), cache) = _
    change _ = (QueryImpl.Stateful.link (fixedNativeSignerImpl tab) nativeMixedImpl (.inr msg)).run (log, cache)
    rw [QueryImpl.Stateful.link_impl_apply_run]
    simp [fixedNativeSignerImpl, StateT.run]
    rfl

private theorem fixedNativeRuntime_coins (tab : Nat × Msg → Option (Signature F)) (oa : ProbComp A)
    (st : FixedNativeState ScalarKey H Device F Msg) :
    (simulateQ (fixedNativeRuntime tab) (nativeTupleLiftCoins oa)).run st = (fun a => (a, st)) <$> oa := by
  induction oa using OracleComp.inductionOn with
  | pure _ => simp [nativeTupleLiftCoins]
  | query_bind n next ih =>
    simp only [nativeTupleLiftCoins, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      fixedNativeRuntime, nativeMixedImpl, StateT.run_lift, bind_pure_comp, Functor.map_map, map_bind] at ih ⊢
    change ((fun a : Fin (n + 1) => (a, st)) <$> schedulerCoin n) >>= _ = _
    rw [bind_map_left]
    exact bind_congr ih

private noncomputable def rawFixedRuntime (tab : Nat × Msg → Option (Signature F)) :
    QueryImpl (RawTupleWithSigner ScalarKey H Root Ix Word F Msg)
      (StateT (FixedNativeState ScalarKey H (Root × (Ix → Word)) F Msg) ProbComp) :=
  fun t => simulateQ (fixedNativeRuntime tab) (reorderRawTupleImpl t)

private def typedFixedState (e : Root × (Ix → Word) ≃ Device × Pad)
    (st : FixedNativeState ScalarKey H (Root × (Ix → Word)) F Msg) :
    FixedNativeState ScalarKey H Device F Msg :=
  (st.1, st.2.1, fun key => (st.2.2 key).map (fun r => (e r).1))

private def restoreFixedState (e : Root × (Ix → Word) ≃ Device × Pad)
    (st : FixedNativeState ScalarKey H (Root × (Ix → Word)) F Msg) :
    PaddingCache H Pad × FixedNativeState ScalarKey H Device F Msg :=
  (fun key => (st.2.2 key).map (fun r => (e r).2), typedFixedState e st)

private theorem map_updateSome {K X Y : Type} [DecidableEq K] (f : X → Y) (c : K → Option X)
    (k : K) (x : X) : (fun k' => (Function.update c k (some x) k').map f) =
      Function.update (fun k' => (c k').map f) k (some (f x)) := by
  funext k'
  by_cases hk : k' = k
  · subst k'
    simp
  · simp [Function.update_of_ne hk]

omit [DecidableEq ScalarKey] [SampleableType Device] [SampleableType Pad] [SampleableType (Root × (Ix → Word))] in
private theorem restoreFixedState_update (e : Root × (Ix → Word) ≃ Device × Pad)
    (st : FixedNativeState ScalarKey H (Root × (Ix → Word)) F Msg) (key : H) (r : Root × (Ix → Word)) :
    restoreFixedState e (st.1, st.2.1, Function.update st.2.2 key (some r)) =
      (Function.update (restoreFixedState e st).1 key (some (e r).2), st.1, st.2.1,
        Function.update (typedFixedState e st).2.2 key (some (e r).1)) := by
  simp only [restoreFixedState, typedFixedState, map_updateSome]

-- The stateful translation uses the two handlers specified by the executable native prover.
private noncomputable def restoredFixedRuntime (e : Root × (Ix → Word) ≃ Device × Pad)
    (tab : Nat × Msg → Option (Signature F)) : QueryImpl (RawTupleWithSigner ScalarKey H Root Ix Word F Msg)
      (StateT (PaddingCache H Pad × FixedNativeState ScalarKey H Device F Msg) ProbComp) :=
  QueryImpl.Stateful.link (restoreRawTupleImpl e) (fixedNativeRuntime tab)

private theorem rawFixedRuntime_device (tab : Nat × Msg → Option (Signature F))
    (key : H) (st : FixedNativeState ScalarKey H (Root × (Ix → Word)) F Msg) :
    (rawFixedRuntime tab (.inl (.inr key))).run st =
      (fun r => (r.1, st.1, st.2.1, r.2)) <$> (Socket.roStep key).run st.2.2 := by
  simp [rawFixedRuntime, reorderRawTupleImpl, fixedNativeRuntime, nativeMixedImpl, StateT.run, Functor.map_map]

omit [SampleableType (Root × (Ix → Word))] in
private theorem restoredFixedRuntime_device (e : Root × (Ix → Word) ≃ Device × Pad)
    (tab : Nat × Msg → Option (Signature F)) (key : H)
    (pads : PaddingCache H Pad) (s : FixedNativeState ScalarKey H Device F Msg) :
    (restoredFixedRuntime e tab (.inl (.inr key))).run (pads, s) = (do
      let a ← (Socket.roStep key).run s.2.2
      match pads key with
      | some pad => pure (e.symm (a.1, pad), pads, s.1, s.2.1, a.2)
      | none =>
        let pad ← $ᵗ Pad
        pure (e.symm (a.1, pad), Function.update pads key (some pad), s.1, s.2.1, a.2)) := by
  rw [restoredFixedRuntime, QueryImpl.Stateful.link_impl_apply_run]
  change _ <$> (simulateQ (fixedNativeRuntime tab) ((liftM
    ((NativeMixedWithSigner ScalarKey H Device F Msg).query (.inl (.inr key))) :
      OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg) Device) >>= _)).run s = _
  rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
  change (_ <$> _ ) >>= _ = _
  simp only [nativeMixedImpl, StateT.run, Functor.map_map]
  change ((fun a => (a.1, s.1, s.2.1, a.2)) <$> (Socket.roStep key).run s.2.2) >>= _ = _
  rw [bind_map_left]
  apply bind_congr
  intro a
  cases hp : pads key with
  | some pad =>
    simp only [simulateQ_pure]
    rfl
  | none =>
    change _ <$> (simulateQ (fixedNativeRuntime tab) (nativeTupleLiftCoins ($ᵗ Pad) >>= _)).run _ = _
    rw [simulateQ_bind, StateT.run_bind, fixedNativeRuntime_coins, bind_map_left]
    simp only [map_bind, simulateQ_pure, StateT.run_pure, map_pure, frame_prod_reshape]


private theorem rawFixedRuntime_step (e : Root × (Ix → Word) ≃ Device × Pad)
    (tab : Nat × Msg → Option (Signature F))
    (t : (RawTupleWithSigner ScalarKey H Root Ix Word F Msg).Domain)
    (st : FixedNativeState ScalarKey H (Root × (Ix → Word)) F Msg) :
    (Prod.map id (restoreFixedState e) <$> (rawFixedRuntime tab t).run st) =ᵈ
      ((restoredFixedRuntime e tab t).run (restoreFixedState e st)) := by
  rcases t with (n | key) | (key | msg)
  · simp [rawFixedRuntime, reorderRawTupleImpl, fixedNativeRuntime, nativeMixedImpl, restoredFixedRuntime,
      restoreFixedState, typedFixedState, QueryImpl.Stateful.link, QueryImpl.Stateful.linkWith, restoreRawTupleImpl,
      StateT.run, Functor.map_map]
    rfl
  · rw [rawFixedRuntime_device, restoredFixedRuntime_device]
    have hp : (restoreFixedState e st).1 key = (st.2.2 key).map (fun r => (e r).2) := rfl
    have ht : (restoreFixedState e st).2.2.2 key = (st.2.2 key).map (fun r => (e r).1) := rfl
    cases h : st.2.2 key with
    | some r =>
      have ht' : (restoreFixedState e st).2.2.2 key = some (e r).1 := by rw [ht, h]; rfl
      rw [Socket.Derived.roStep_run_cached _ _ h, Socket.Derived.roStep_run_cached _ _ ht']
      simp [hp, h, Prod.map]
    | none =>
      have ht' : (restoreFixedState e st).2.2.2 key = none := by simp [ht, h]
      rw [Socket.roStep_run_fresh _ _ h, Socket.roStep_run_fresh _ _ ht']
      simp only [hp, h, Option.map_none, Functor.map_map, bind_map_left]
      let pack (x : Device × Pad) := (e.symm x, Function.update (restoreFixedState e st).1 key (some x.2),
        st.1, st.2.1, Function.update (typedFixedState e st).2.2 key (some x.1))
      have uniform := (SampleableType.map_uniformSample_evalDistEq_of_bijective e.bijective).map pack
      rw [Functor.map_map, SampleableType.uniformSample_prod_eq_bind] at uniform
      simp only [pack, e.symm_apply_apply, map_bind, map_pure] at uniform
      simp only [Prod.map, id_eq, restoreFixedState_update]
      exact uniform
  · change _ =ᵈ (restoredFixedRuntime e tab (.inr (.inl key))).run
      ((restoreFixedState e st).1, (restoreFixedState e st).2)
    rw [restoredFixedRuntime, QueryImpl.Stateful.link_impl_apply_run]
    simp only [restoreRawTupleImpl, StateT.run_lift, bind_pure_comp, simulateQ_map, simulateQ_spec_query,
      StateT.run_map, Functor.map_map, frame_prod_reshape]
    simp only [rawFixedRuntime, reorderRawTupleImpl, simulateQ_spec_query, fixedNativeRuntime, nativeMixedImpl,
      StateT.run, Functor.map_map, restoreFixedState, typedFixedState]
    rfl
  · simp [rawFixedRuntime, reorderRawTupleImpl, fixedNativeRuntime, restoredFixedRuntime,
      restoreFixedState, typedFixedState, QueryImpl.Stateful.link, QueryImpl.Stateful.linkWith, restoreRawTupleImpl,
      StateT.run]
    rfl


private def emptyFixedNativeState : FixedNativeState ScalarKey H Device F Msg :=
  ((0, []), fun _ => none, fun _ => none)

/-- The raw game projects to the translated native game with the exact original signer
ordinal/log and the same retained device oracle cache. -/
private theorem rawFixedProver_state (e : Root × (Ix → Word) ≃ Device × Pad)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (tab : Nat × Msg → Option (Signature F)) :
    (fun z => (z.1, typedFixedState e z.2)) <$>
        (simulateQ (fixedNativeRuntime tab) (reorderRawTuple P)).run emptyFixedNativeState =ᵈ
      (simulateQ (fixedNativeRuntime tab) (restoreRawTuple e P)).run emptyFixedNativeState := by
  have hr : simulateQ (fixedNativeRuntime tab) (reorderRawTuple P) = simulateQ (rawFixedRuntime tab) P :=
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) P
  rw [hr]
  have h := (evalDistEq_map_run_simulateQ_eq_of_query_evalDistEq_map_eq
    (rawFixedRuntime tab) (restoredFixedRuntime e tab) (restoreFixedState e)
    (rawFixedRuntime_step e tab) P emptyFixedNativeState).map (fun z => (z.1, z.2.2))
  have hstate : restoreFixedState e (emptyFixedNativeState (ScalarKey := ScalarKey) (H := H)
      (Device := Root × (Ix → Word)) (F := F) (Msg := Msg)) = ((fun _ => none), emptyFixedNativeState) := rfl
  rw [hstate, restoredFixedRuntime, QueryImpl.Stateful.simulateQ_link_run] at h
  simp only [Functor.map_map, Prod.map, id_eq] at h
  simp only [restoreRawTuple, StateT.run'_eq, simulateQ_map, StateT.run_map]
  exact h

private def readNative {n : ℕ} (key : Fin n → Out → ScalarKey ⊕ H)
    (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool)
    (z : Out × FixedNativeState ScalarKey H Device F Msg) : ProbComp Bool :=
  (fun r => nativeAccepts z.1 z.2.1.2 r.1) <$>
    (simulateQ nativeMixedImpl (seqFin fun i => askNativeMixed (key i z.1))).run z.2.2

private theorem fixedNativeSignedVerify_runtime {n : ℕ} (key : Fin n → Out → ScalarKey ⊕ H)
    (P : OracleComp (NativeMixedWithSigner ScalarKey H Device F Msg) Out)
    (tab : Nat × Msg → Option (Signature F))
    (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool) :
    fixedNativeSignedVerify key P tab nativeAccepts =
      (simulateQ (fixedNativeRuntime tab) P).run emptyFixedNativeState >>= readNative key nativeAccepts := by
  rw [fixedNativeRuntime_link]
  change _ = (simulateQ (QueryImpl.Stateful.link (fixedNativeSignerImpl tab) nativeMixedImpl) P).run
    ((0, []), (fun _ => none), (fun _ => none)) >>= _
  rw [QueryImpl.Stateful.simulateQ_link_run, bind_map_left]
  simp only [fixedNativeSignedVerify, scanNativeMixed, fixedNativeSignerProver, bind_map_left, simulateQ_bind,
    simulateQ_pure, StateT.run_bind, StateT.run_pure, map_bind, map_pure, readNative]
  exact bind_congr fun _ => by rw [bind_pure_comp]; rfl

def projectRawTupleReply (e : Root × (Ix → Word) ≃ Device × Pad) :
    Nat ⊕ (Root × (Ix → Word)) → Nat ⊕ Device :=
  Sum.map id (fun a => (e a).1)

private def projectedNativeCache (e : Root × (Ix → Word) ≃ Device × Pad)
    (cache : NativeMixedCache ScalarKey H (Root × (Ix → Word))) : NativeMixedCache ScalarKey H Device :=
  (cache.1, fun key => (cache.2 key).map (fun a => (e a).1))

private theorem readNative_step_projected (e : Root × (Ix → Word) ≃ Device × Pad)
    (key : ScalarKey ⊕ H) (cache : NativeMixedCache ScalarKey H (Root × (Ix → Word))) :
    (fun z => (projectRawTupleReply e z.1, projectedNativeCache e z.2)) <$>
        (simulateQ nativeMixedImpl (askNativeMixed key)).run cache =ᵈ
      (simulateQ nativeMixedImpl (askNativeMixed key)).run (projectedNativeCache e cache) := by
  cases key with
  | inl s =>
    simp only [askNativeMixed, simulateQ_map, simulateQ_spec_query, StateT.run_map]
    simp only [nativeMixedImpl, StateT.run, Functor.map_map]
    rfl
  | inr h =>
    have ht : (projectedNativeCache e cache).2 h = (cache.2 h).map (fun a => (e a).1) := rfl
    simp only [askNativeMixed, simulateQ_map, simulateQ_spec_query, StateT.run_map]
    simp only [nativeMixedImpl, StateT.run, Functor.map_map]
    change (_ <$> (Socket.roStep h).run cache.2) =ᵈ
      (_ <$> (Socket.roStep h).run (projectedNativeCache e cache).2)
    cases hc : cache.2 h with
    | some a =>
      have ht' : (projectedNativeCache e cache).2 h = some (e a).1 := by rw [ht, hc]; rfl
      rw [Socket.Derived.roStep_run_cached _ _ hc, Socket.Derived.roStep_run_cached _ _ ht']
      simp [projectRawTupleReply, projectedNativeCache]
    | none =>
      have ht' : (projectedNativeCache e cache).2 h = none := by simp [ht, hc]
      rw [Socket.roStep_run_fresh _ _ hc, Socket.roStep_run_fresh _ _ ht']
      simp only [Functor.map_map]
      let pack (a : Device) := (Sum.inr (α := Nat) a, cache.1,
        Function.update (projectedNativeCache e cache).2 h (some a))
      have uniform := (uniform_projection_of_equiv e).map pack
      simp only [Functor.map_map, pack] at uniform
      simp only [projectRawTupleReply, projectedNativeCache, map_updateSome]
      exact uniform

private theorem readNative_projected {n : ℕ} (e : Root × (Ix → Word) ≃ Device × Pad)
    (keys : Fin n → ScalarKey ⊕ H) (cache : NativeMixedCache ScalarKey H (Root × (Ix → Word))) :
    (fun z => ((fun i => projectRawTupleReply e (z.1 i)), projectedNativeCache e z.2)) <$>
      (simulateQ nativeMixedImpl (seqFin fun i => askNativeMixed (keys i))).run cache =ᵈ
      (simulateQ nativeMixedImpl (seqFin fun i => askNativeMixed (keys i))).run (projectedNativeCache e cache) := by
  induction n generalizing cache with
  | zero =>
    simp only [seqFin, simulateQ_pure, StateT.run_pure, map_pure]
    have he : (fun i : Fin 0 => projectRawTupleReply e i.elim0) = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [he]
  | succ n ih =>
    let askRaw (i : Fin (n + 1)) := askNativeMixed (Device := Root × (Ix → Word)) (keys i)
    let askTyped (i : Fin (n + 1)) := askNativeMixed (Device := Device) (keys i)
    let project (z : (Nat ⊕ (Root × (Ix → Word))) × NativeMixedCache ScalarKey H (Root × (Ix → Word))) :=
      (projectRawTupleReply e z.1, projectedNativeCache e z.2)
    let finish (a : (Nat ⊕ Device) × NativeMixedCache ScalarKey H Device) :
        ProbComp ((Fin (n + 1) → Nat ⊕ Device) × NativeMixedCache ScalarKey H Device) :=
      (fun r => (Fin.cons a.1 r.1, r.2)) <$>
        (simulateQ nativeMixedImpl (seqFin fun i => askTyped i.succ)).run a.2
    simp only [seqFin, simulateQ_bind, StateT.run_bind, map_bind, bind_pure_comp, simulateQ_map, StateT.run_map]
    refine (EvalDistEq.bind_right _ (g := fun a => finish (project a)) fun a => ?_).trans ?_
    · have hr := (ih (fun i => keys i.succ) a.2).map (fun rp => (Fin.cons (α := fun _ => Nat ⊕ Device) (projectRawTupleReply e a.1) rp.1, rp.2))
      simp only [Functor.map_map] at hr ⊢
      convert hr using 2
      funext z
      congr 1
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    · have he := bind_map_left project ((simulateQ nativeMixedImpl (askRaw 0)).run cache) finish
      rw [← he]
      exact (readNative_step_projected e (keys 0) cache).bind_left finish

/-- Both original games have identical acceptance laws at every fixed signing table.
The raw version tests only the retained device coordinates and the original physical signer log. -/
theorem fixedNativeVerify_restoreRawTuple {n : ℕ} (e : Root × (Ix → Word) ≃ Device × Pad)
    (key : Fin n → Out → ScalarKey ⊕ H)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (tab : Nat × Msg → Option (Signature F))
    (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool) :
    fixedNativeSignedVerify key (reorderRawTuple P) tab
        (fun o log a => nativeAccepts o log (fun i => projectRawTupleReply e (a i))) =ᵈ
      fixedNativeSignedVerify key (restoreRawTuple e P) tab nativeAccepts := by
  rw [fixedNativeSignedVerify_runtime, fixedNativeSignedVerify_runtime]
  refine (EvalDistEq.bind_right _ (g := fun z => readNative key nativeAccepts (z.1, typedFixedState e z.2))
      fun z => ?_).trans ?_
  · have h := (readNative_projected e (fun i => key i z.1) z.2.2).map
      (fun r => nativeAccepts z.1 z.2.1.2 r.1)
    simp only [Functor.map_map] at h
    exact h
  · rw [← bind_map_left]
    exact (rawFixedProver_state e P tab).bind_left _


variable {Point : Type} [DecidableEq Msg] [Field F] [Fintype F] [AddCommGroup Point] [Module F Point]

/-- The raw tuple verifier and the restored native verifier have the same acceptance law
with a physical randomized signer. The winning test receives the original message log. -/
theorem liveNativeVerify_restoreRawTuple {n : ℕ} (e : Root × (Ix → Word) ≃ Device × Pad)
    (key : Fin n → Out → ScalarKey ⊕ H)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool)
    (xModOrder : Point → F) (G : Point) (hash : Msg → F) (secret : F) :
    deviceRun xModOrder G hash secret (nativeSignedVerify key (reorderRawTuple P)
        (fun o log a => nativeAccepts o log (fun i => projectRawTupleReply e (a i)))) =ᵈ
      deviceRun xModOrder G hash secret (nativeSignedVerify key (restoreRawTuple e P) nativeAccepts) := by
  let raw := nativeSignedVerify key (reorderRawTuple P)
    (fun o log a => nativeAccepts o log (fun i => projectRawTupleReply e (a i)))
  let typed := nativeSignedVerify key (restoreRawTuple e P) nativeAccepts
  obtain ⟨kr, hr⟩ := Table.finiteKeys raw
  obtain ⟨kt, ht⟩ := Table.finiteKeys typed
  let keys := kr ++ kt
  have hr' : IsQueryBoundP raw (fun t => Table.outside keys t = true) 0 :=
    IsQueryBoundP.of_imp (fun t => by cases t <;> simp [keys, Table.outside]; tauto) hr
  have ht' : IsQueryBoundP typed (fun t => Table.outside keys t = true) 0 :=
    IsQueryBoundP.of_imp (fun t => by cases t <;> simp [keys, Table.outside]) ht
  let ensemble := Table.prefill (Table.drawAt xModOrder G hash secret) keys (fun _ => none)
  let fixed (cache : SigningCache F Msg) (address : ℕ × Msg) := (cache address).getD none
  have live (pc : OracleComp (Table.ReplySpec F Msg) Bool)
      (hp : IsQueryBoundP pc (fun t => Table.outside keys t = true) 0) :
      (ensemble >>= fun c => simulateQ (Table.fixed (fixed c)) pc) =ᵈ
        deviceRun xModOrder G hash secret pc := by
    rw [deviceRun, Table.live_output]
    exact Table.fixedTable _ _ _ none hp
  refine (live raw hr').symm.trans ((EvalDistEq.bind_right _ fun c => ?_).trans (live typed ht'))
  dsimp only [raw, typed]
  rw [nativeSignedVerify_fixed, nativeSignedVerify_fixed]
  exact fixedNativeVerify_restoreRawTuple e key P (fixed c) nativeAccepts


end Fixed

section Auxiliary

/-- The state of the auxiliary ports is the original signing ordinal/log and the
scalar random-oracle cache. Neither port writes the tuple cache. -/
abbrev RawTupleAuxState (ScalarKey F Msg : Type) := PassLog F Msg × Socket.Cache ScalarKey FieldWord

def emptyRawTupleAux : RawTupleAuxState ScalarKey F Msg := ((0, []), fun _ => none)

/-- The native scalar oracle keeps the raw word until reduction on each read. A fixed
signer cell is addressed by ordinal and message, and advances the chronological log. -/
noncomputable def fixedRawTupleAux [DecidableEq ScalarKey]
    (tab : Nat × Msg → Option (Signature F)) :
    QueryImpl ((ScalarKey →ₒ Nat) + (Msg →ₒ Option (Signature F)))
      (StateT (RawTupleAuxState ScalarKey F Msg) ProbComp)
  | .inl key => fun st => (fun r => (bbsScalarView r.1, st.1, r.2)) <$> (Socket.roStep key).run st.2
  | .inr msg => fun st => let v := tab (st.1.1, msg); pure (v, advanceLog st.1 msg v, st.2)

variable [DecidableEq ScalarKey] [DecidableEq H] [SampleableType (Root × (Ix → Word))]

/-- The independently stateful tuple and auxiliary oracle handlers for one fixed table. -/
noncomputable def fixedRawTupleRuntime (tab : Nat × Msg → Option (Signature F)) :
    QueryImpl (RawTupleWithSigner ScalarKey H Root Ix Word F Msg)
      (StateT (RawTupleAuxState ScalarKey F Msg × Socket.Cache H (Root × (Ix → Word))) ProbComp)
  | .inl t => fun st => (fun r => (r.1, st.1, r.2)) <$> (Socket.roImpl t).run st.2
  | .inr t => fun st => (fun r => (r.1, r.2, st.2)) <$> (fixedRawTupleAux tab t).run st.1

private def splitRawTupleState (st : FixedNativeState ScalarKey H (Root × (Ix → Word)) F Msg) :
    RawTupleAuxState ScalarKey F Msg × Socket.Cache H (Root × (Ix → Word)) :=
  ((st.1, st.2.1), st.2.2)

private theorem rawFixedRuntime_aux_step (tab : Nat × Msg → Option (Signature F))
    (t : (RawTupleWithSigner ScalarKey H Root Ix Word F Msg).Domain)
    (st : FixedNativeState ScalarKey H (Root × (Ix → Word)) F Msg) :
    Prod.map id splitRawTupleState <$> (rawFixedRuntime tab t).run st =
      (fixedRawTupleRuntime tab t).run (splitRawTupleState st) := by
  rcases t with (n | key) | (key | msg)
  · simp [rawFixedRuntime, reorderRawTupleImpl, fixedRawTupleRuntime, fixedNativeRuntime,
      splitRawTupleState, Socket.roImpl, nativeMixedImpl, StateT.run, Functor.map_map]
    rfl
  · simp [rawFixedRuntime, reorderRawTupleImpl, fixedRawTupleRuntime, fixedNativeRuntime,
      splitRawTupleState, Socket.roImpl, nativeMixedImpl, StateT.run, Functor.map_map]
  · simp [rawFixedRuntime, reorderRawTupleImpl, fixedRawTupleRuntime, fixedRawTupleAux, fixedNativeRuntime,
      splitRawTupleState, nativeMixedImpl, StateT.run, Functor.map_map]
  · simp [rawFixedRuntime, reorderRawTupleImpl, fixedRawTupleRuntime, fixedRawTupleAux, fixedNativeRuntime,
      splitRawTupleState, StateT.run]

/-- The ordinary fixed native verification of a raw prover is exactly the independently
stateful tuple/auxiliary run followed by the verifier reads from the same caches. -/
theorem fixedNativeRawVerify_eq_aux {n : ℕ} (key : Fin n → Out → ScalarKey ⊕ H)
    (P : OracleComp (RawTupleWithSigner ScalarKey H Root Ix Word F Msg) Out)
    (tab : Nat × Msg → Option (Signature F))
    (accept : Out → Log F Msg → (Fin n → Nat ⊕ (Root × (Ix → Word))) → Bool) :
    fixedNativeSignedVerify key (reorderRawTuple P) tab accept = (do
      let z ← (simulateQ (fixedRawTupleRuntime tab) P).run (emptyRawTupleAux, fun _ => none)
      let replies ← (simulateQ nativeMixedImpl (seqFin fun i => askNativeMixed (key i z.1))).run (z.2.1.2, z.2.2)
      pure (accept z.1 z.2.1.1.2 replies.1)) := by
  rw [fixedNativeSignedVerify_runtime]
  have he : simulateQ (fixedNativeRuntime tab) (reorderRawTuple P) = simulateQ (rawFixedRuntime tab) P :=
    QueryImpl.simulateQ_simulateQ_eq_of_apply (fun _ => rfl) P
  rw [he]
  have h := map_run_simulateQ_eq_of_query_map_eq (rawFixedRuntime tab) (fixedRawTupleRuntime tab)
    splitRawTupleState (rawFixedRuntime_aux_step tab) P emptyFixedNativeState
  have hs : splitRawTupleState (emptyFixedNativeState (ScalarKey := ScalarKey) (H := H)
      (Device := Root × (Ix → Word)) (F := F) (Msg := Msg)) = (emptyRawTupleAux, fun _ => none) := rfl
  rw [hs] at h
  rw [← h, bind_map_left]
  exact bind_congr fun _ => by
    rw [readNative, bind_pure_comp]
    rfl

end Auxiliary
end DeviceBinding.Signing
