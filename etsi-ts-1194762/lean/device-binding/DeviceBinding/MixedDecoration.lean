-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedOracleRun

/-! # Verification with oracle-supplied proof decorations -/

open OracleComp OracleSpec

namespace DeviceBinding

set_option exponentiation.threshold 1024

variable {ScalarKey DeviceKey Device Out : Type}

/-- Read the native reply belonging to one profile address. -/
def askNativeMixed (key : ScalarKey ⊕ DeviceKey) :
    OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) (Nat ⊕ Device) :=
  match key with
  | .inl s => Sum.inl <$> (NativeMixedSpec ScalarKey DeviceKey Device).query (.inl (.inr s))
  | .inr d => Sum.inr <$> (NativeMixedSpec ScalarKey DeviceKey Device).query (.inr d)

theorem translateMixed_askNativeMixed (key : ScalarKey ⊕ DeviceKey) :
    translateMixed (askNativeMixed (Device := Device) key) = mixedReply key <$> askMixed key := by
  cases key <;> simp only [askNativeMixed, translateMixed, translateMixedImpl,
    simulateQ_map, simulateQ_spec_query, Functor.map_map] <;> rfl

private theorem translateMixed_collectNative : ∀ {n : Nat} (keys : Fin n → ScalarKey ⊕ DeviceKey),
    translateMixed (Star.seqFin fun i => askNativeMixed (Device := Device) (keys i)) =
      (fun a i => mixedReply (keys i) (a i)) <$> collectMixed keys
  | 0, _ => by
      simp only [Star.seqFin, translateMixed, simulateQ_pure, collectMixed, map_pure, pure_inj]
      funext i
      exact Fin.elim0 i
  | n + 1, keys => by
      simp only [Star.seqFin, collectMixed]
      change simulateQ translateMixedImpl _ = _
      rw [simulateQ_bind]
      change (translateMixed (askNativeMixed (keys 0)) >>= fun x =>
        simulateQ translateMixedImpl _) = _
      rw [translateMixed_askNativeMixed, bind_map_left]
      simp only [simulateQ_bind, simulateQ_pure, map_bind]
      apply bind_congr
      intro a
      change (translateMixed (Star.seqFin fun i : Fin n => askNativeMixed (keys i.succ)) >>= _)
        = _
      rw [translateMixed_collectNative (fun i => keys i.succ), bind_map_left]
      simp only [map_pure]
      apply bind_congr
      intro rest
      apply congrArg pure
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- The native verifier reads the same addresses in the same order as the decorator. -/
def scanNativeMixed {n : Nat} (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out) :
    OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) (Out × (Fin n → Nat ⊕ Device)) := do
  let o ← P
  let replies ← Star.seqFin (fun i => askNativeMixed (key i o))
  pure (o, replies)

/-- Reading native answers is the projection of obtaining the actual decorations. -/
theorem translateMixed_scanNativeMixed {n : Nat} (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out) :
    translateMixed (scanNativeMixed key P) =
      (fun z => (z.1, fun i => mixedReply (key i z.1) (z.2 i))) <$> decorateMixed key P := by
  unfold translateMixed scanNativeMixed decorateMixed
  simp only [simulateQ_bind, simulateQ_pure, map_bind, map_pure]
  apply bind_congr
  intro o
  change (translateMixed (Star.seqFin fun i => askNativeMixed (key i o)) >>= _) = _
  rw [translateMixed_collectNative, bind_map_left]

variable [DecidableEq ScalarKey] [DecidableEq DeviceKey] [SampleableType Device]

private theorem mixedStep_support (key : ScalarKey ⊕ DeviceKey)
    (c : PaddedMixedCache ScalarKey DeviceKey Device)
    {z : (FieldWord × Device) × PaddedMixedCache ScalarKey DeviceKey Device}
    (hz : z ∈ support ((Socket.roStep key).run c)) :
    z.2 key = some z.1 ∧ ∀ k a, c k = some a → z.2 k = some a := by
  cases hc : c key with
  | none =>
      rw [Socket.roStep_run_fresh _ _ hc, support_map] at hz
      obtain ⟨a, _, rfl⟩ := hz
      refine ⟨Function.update_self _ _ _, fun k v hv => ?_⟩
      have hn : k ≠ key := fun he => by simp [he, hc] at hv
      change Function.update c key (some a) k = some v
      rw [Function.update_of_ne hn]
      exact hv
  | some a =>
      rw [Socket.Derived.roStep_run_cached _ _ hc, support_pure, Set.mem_singleton_iff] at hz
      subst z
      exact ⟨hc, fun _ _ h => h⟩

private theorem collectMixed_run_succ {n : Nat} (keys : Fin (n + 1) → ScalarKey ⊕ DeviceKey)
    (c : PaddedMixedCache ScalarKey DeviceKey Device) :
    (simulateQ Socket.roImpl (collectMixed keys)).run c = (do
      let a ← (Socket.roStep (keys 0)).run c
      let rest ← (simulateQ Socket.roImpl (collectMixed (fun i => keys i.succ))).run a.2
      pure (Fin.cons a.1 rest.1, rest.2)) := by
  simp only [collectMixed, Star.seqFin, askMixed, simulateQ_bind, simulateQ_spec_query,
    Socket.roImpl, StateT.run_bind, simulateQ_pure, StateT.run_pure]

/-- Every stored decoration is present in the final cache, including on repeated addresses.
    Earlier cache entries are preserved. -/
theorem collectMixed_run_support : ∀ {n : Nat} (keys : Fin n → ScalarKey ⊕ DeviceKey)
    (c : PaddedMixedCache ScalarKey DeviceKey Device)
    {z : (Fin n → FieldWord × Device) × PaddedMixedCache ScalarKey DeviceKey Device},
    z ∈ support ((simulateQ Socket.roImpl (collectMixed keys)).run c) →
      (∀ i, z.2 (keys i) = some (z.1 i)) ∧ ∀ k a, c k = some a → z.2 k = some a
  | 0, _, c, z, hz => by
      simp only [collectMixed, Star.seqFin, simulateQ_pure, StateT.run_pure, support_pure,
        Set.mem_singleton_iff] at hz
      subst z
      exact ⟨fun i => Fin.elim0 i, fun _ _ h => h⟩
  | n + 1, keys, c, z, hz => by
      rw [collectMixed_run_succ, mem_support_bind_iff] at hz
      obtain ⟨a, ha, hz⟩ := hz
      rw [mem_support_bind_iff] at hz
      obtain ⟨rest, hrest, hz⟩ := hz
      rw [support_pure, Set.mem_singleton_iff] at hz
      subst z
      have hs := mixedStep_support (keys 0) c ha
      have ht := collectMixed_run_support (fun i => keys i.succ) a.2 hrest
      refine ⟨fun i => Fin.cases ?_ (fun i => ?_) i, fun k v hv => ht.2 k v (hs.2 k v hv)⟩
      · exact ht.2 _ _ hs.1
      · exact ht.1 i

/-- Once decorations are cached, ordinary verification rereads the same answers without a draw. -/
theorem collectMixed_run_cached : ∀ {n : Nat} (keys : Fin n → ScalarKey ⊕ DeviceKey)
    (c : PaddedMixedCache ScalarKey DeviceKey Device) (a : Fin n → FieldWord × Device),
    (∀ i, c (keys i) = some (a i)) →
      (simulateQ Socket.roImpl (collectMixed keys)).run c = pure (a, c)
  | 0, _, _, a, _ => by
      have ha : a = Fin.elim0 := funext (fun i => Fin.elim0 i)
      simp only [ha, collectMixed, Star.seqFin, simulateQ_pure, StateT.run_pure]
  | n + 1, keys, c, a, hc => by
      rw [collectMixed_run_succ, Socket.Derived.roStep_run_cached _ _ (hc 0), pure_bind]
      rw [collectMixed_run_cached (fun i => keys i.succ) c (fun i => a i.succ) (fun i => hc i.succ),
        pure_bind]
      congr 2
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

/-- Lazy execution of the decorated verifier, with the frozen compact acceptance test. -/
def verifyDecoratedMixed {n : Nat} {Stmt Proof Commit : Fin n → Type}
    [DecidableEq (FieldWord × Device)]
    (S : Star.StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
      (Out × (Fin n → FieldWord × Device)))
    (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out) : ProbComp Bool :=
  Socket.runRO (do
    let z ← decorateMixed key P
    let values ← collectMixed (S.hashOf · z)
    pure (S.accepts z values))

/-- If adding samples leaves the parsed hash addresses unchanged, rereading the decorations and
    running the frozen acceptance test is the same experiment as using the saved answers. -/
theorem verifyDecoratedMixed_eq {n : Nat} {Stmt Proof Commit : Fin n → Type}
    [DecidableEq (FieldWord × Device)]
    (S : Star.StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
      (Out × (Fin n → FieldWord × Device)))
    (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out)
    (hkey : ∀ i z, S.hashOf i z = key i z.1) :
    verifyDecoratedMixed S key P =
      Socket.runRO ((fun z => S.accepts z z.2) <$> decorateMixed key P) := by
  simp only [verifyDecoratedMixed, Socket.runRO, decorateMixed, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, map_bind, map_pure, bind_assoc, pure_bind]
  apply bind_congr
  intro z
  apply OracleComp.bind_congr_of_forall_mem_support _
  intro a ha
  have h := (collectMixed_run_support (fun i => key i z.1) z.2 ha).1
  have he : (fun i => S.hashOf i (z.1, a.1)) = fun i => key i z.1 := funext fun i => hkey i _
  simp only [pure_bind, he, collectMixed_run_cached _ _ _ h]

/-- Distributional game equivalence after supplying the native acceptance adapter. -/
theorem verifyDecoratedMixed_native {n : Nat} {Stmt Proof Commit : Fin n → Type}
    [DecidableEq (FieldWord × Device)]
    (S : Star.StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
      (Out × (Fin n → FieldWord × Device)))
    (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) Out)
    (nativeAccepts : Out → (Fin n → Nat ⊕ Device) → Bool)
    (hkey : ∀ i z, S.hashOf i z = key i z.1)
    (haccept : ∀ o a, S.accepts (o, a) a =
      nativeAccepts o (fun i => mixedReply (key i o) (a i))) :
    verifyDecoratedMixed S key P =ᵈ
      ((fun z => nativeAccepts z.1 z.2) <$>
        (Prod.fst <$> (simulateQ nativeMixedImpl (scanNativeMixed key P)).run
          ((fun _ => none), (fun _ => none)))) := by
  rw [verifyDecoratedMixed_eq S key P hkey]
  have he : (fun z : Out × (Fin n → FieldWord × Device) => S.accepts z z.2) =
      (fun z => nativeAccepts z.1 z.2) ∘ (fun z => (z.1, fun i => mixedReply (key i z.1) (z.2 i))) :=
    funext fun z => haccept z.1 z.2
  have he' : (fun z => S.accepts z z.2) <$> decorateMixed key P =
      (fun z => nativeAccepts z.1 z.2) <$> translateMixed (scanNativeMixed key P) := by
    rw [translateMixed_scanNativeMixed, Functor.map_map, he]
    rfl
  rw [he']
  have h := (translateMixed_output (scanNativeMixed key P)).map (fun z => nativeAccepts z.1 z.2)
  simpa only [Socket.runRO, simulateQ_map, StateT.run_map, Functor.map_map] using h

end DeviceBinding
