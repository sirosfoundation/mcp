-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.InnerDigestNativeVerify

/-! # Exact native verification at a fixed inner digest table

The logical root cache pulls back along the injective typed-key embedding.
Forwarding the raw prover and verifier therefore gives the same native
scalar and device answers and the same chronological signing log. -/

namespace DeviceBinding.InnerDigestNative

open OracleComp OracleSpec ENNReal Socket Star

set_option exponentiation.threshold 1024
set_option maxRecDepth 3500
set_option maxHeartbeats 2000000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {limbs reps : Nat} {Out A : Type}

section Fixed

private abbrev LogicalHashState (limbs reps : Nat) := InnerDigestLogical.BindingState ByteArray (BindingTail limbs reps)
private abbrev Pass := Signing.PassLog P256Scalar ByteArray
private abbrev NativeState (limbs reps : Nat) := DerivedAuxiliary.SignedAuxState ScalarKey P256Scalar ByteArray ×
  Cache LogicalDeviceKey BindingDigest × Cache (DerivationKey limbs reps) FieldWord

private def initialRuntime : NativeState limbs reps := (DerivedAuxiliary.emptySignedAuxState, fun _ => none, fun _ => none)
private def initialRoute : State limbs reps := (fun _ => none, fun _ => none)
private def initialAux : AuxState limbs reps := (fun _ => none, fun _ => none)

private def composeState {U V S T : Type} {sp : OracleSpec U} {sq : OracleSpec V} {M : Type → Type} [Monad M]
    (first : QueryImpl sp (StateT S (OracleComp sq))) (next : QueryImpl sq (StateT T M)) :
    QueryImpl sp (StateT (S × T) M) :=
  fun t st => (fun r => (r.1.1, r.1.2, r.2)) <$> (simulateQ next ((first t).run st.1)).run st.2

private theorem composeState_run {U V S T O : Type} {sp : OracleSpec U} {sq : OracleSpec V}
    {M : Type → Type} [Monad M] [LawfulMonad M]
    (first : QueryImpl sp (StateT S (OracleComp sq))) (next : QueryImpl sq (StateT T M))
    (P : OracleComp sp O) (s : S) (t : T) :
    (simulateQ next ((simulateQ first P).run s)).run t =
      (fun r => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (composeState first next) P).run (s, t) := by
  apply simulateQ_StateT_StateT_compose first next
  intro q s t
  simp only [composeState, StateT.run, Functor.map_map]
  exact (id_map _).symm

private noncomputable def drawSignature (secret : P256Scalar) (digest : BindingDigest) :
    ProbComp (Option (Signing.Signature P256Scalar)) :=
  Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative digest)

private noncomputable def compiledSigner (secret : P256Scalar) :
    QueryImpl (Source limbs reps) (StateT (AuxState limbs reps × Pass)
      (OracleComp (InnerSpec ByteArray (BindingTail limbs reps)))) :=
  composeState (DerivedAuxiliary.inlineImpl auxImpl) (InnerDigestSigning.impl (drawSignature secret))

private noncomputable def fixedRuntime (digests : ByteArray → BindingDigest) (secret : P256Scalar) :=
  composeState (compiledSigner (limbs := limbs) (reps := reps) secret)
    (InnerDigestLogical.fixedDigest (Tail := BindingTail limbs reps) digests)

private noncomputable def nativeRuntime (digests : ByteArray → BindingDigest) (secret : P256Scalar) :
    QueryImpl (Target limbs reps) (StateT (NativeState limbs reps) ProbComp) :=
  DerivedAuxiliary.separateDerived (DerivedAuxiliary.liveSignedAux p256XModOrder p256Generator
    (InnerDigestSigning.p256Representative ∘ digests) secret)

private noncomputable def forwardedRuntime (digests : ByteArray → BindingDigest) (secret : P256Scalar) :=
  composeState (forwardImpl digests) (nativeRuntime (limbs := limbs) (reps := reps) digests secret)

/-- Encode a typed logical binding key into the canonical raw verifier address. -/
def packedKey : (ByteArray × BindingTail limbs reps) ↪ LogicalDeviceKey where
  toFun := fun key => (key.1, BindingTail.toBytes limbs reps key.2)
  inj' := by
    rintro ⟨msg, tail⟩ ⟨msg', tail'⟩ h
    obtain ⟨hm, ht⟩ := Prod.mk.inj h
    exact Prod.ext hm ((BindingTail.toBytes limbs reps).injective ht)

private def projectRuntime (s : State limbs reps × NativeState limbs reps) :
    (AuxState limbs reps × Pass) × LogicalHashState limbs reps :=
  (((s.2.1.2, s.2.2.2), s.2.1.1), s.1.1, s.1.2, s.2.2.1 ∘ packedKey)

private theorem roStep_pullback {K J V : Type} [DecidableEq K] [DecidableEq J] [SampleableType V]
    (pack : K ↪ J) (key : K) (c : Cache J V) :
    (fun z => (z.1, z.2 ∘ pack)) <$> (roStep (pack key)).run c = (roStep key).run (c ∘ pack) := by
  cases h : c (pack key) with
  | none =>
    rw [roStep_run_fresh _ _ h, roStep_run_fresh _ _ (show (c ∘ pack) key = none from h), Functor.map_map]
    have he (v : V) : Function.update c (pack key) (some v) ∘ pack = Function.update (c ∘ pack) key (some v) := by
      funext j
      by_cases hj : j = key
      · subst j
        simp
      · have hp : pack j ≠ pack key := fun eq => hj (pack.injective eq)
        simp [Function.comp_def, hj, hp]
    simp only [he]
  | some v => rw [Socket.Derived.roStep_run_cached _ _ h,
      Socket.Derived.roStep_run_cached _ _ (show (c ∘ pack) key = some v from h), map_pure]

private theorem signerCoins (P : ProbComp A) (secret : P256Scalar) (log : Pass) :
    (simulateQ (InnerDigestSigning.impl (Msg := ByteArray) (Tail := BindingTail limbs reps) (drawSignature secret))
      (liftComp P (SignedSpec limbs reps))).run log =
      (fun a => (a, log)) <$> liftComp P (InnerSpec ByteArray (BindingTail limbs reps)) := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_bind, liftComp_liftM_query, liftComp_liftM_query,
      simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ (InnerDigestSigning.impl (drawSignature secret))
      (liftM ((SignedSpec limbs reps).query (.inl (.inl (.inl n)))))).run log >>= _ = _
    rw [simulateQ_spec_query]
    simp only [InnerDigestSigning.impl, StateT.run_lift, bind_assoc, pure_bind]
    exact bind_congr ih

private theorem nativeCoins (P : ProbComp A) (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (st : NativeState limbs reps) :
    (simulateQ (nativeRuntime digests secret) (liftComp P (Target limbs reps))).run st = (fun a => (a, st)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
    rw [liftComp_bind, liftComp_liftM_query, simulateQ_bind, StateT.run_bind, map_bind]
    change (simulateQ (nativeRuntime digests secret)
      (liftM ((Target limbs reps).query (.inl (.inl (.inl n)))))).run st >>= _ = _
    rw [simulateQ_spec_query]
    have he : (nativeRuntime digests secret (.inl (.inl (.inl n)))).run st =
        (fun a => (a, st)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
      simp [nativeRuntime, DerivedAuxiliary.separateDerived, DerivedAuxiliary.separateImpl, Socket.twoImpl, StateT.run_lift]
      rfl
    rw [he]
    change (liftM (unifSpec.query n) : ProbComp (Fin (n + 1))) >>= (fun a =>
      (simulateQ (nativeRuntime digests secret) (liftComp (next a) (Target limbs reps))).run st) = _
    exact bind_congr ih


private theorem fixedRuntime_base (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (t : (SignedSpec limbs reps).Domain) (st : (AuxState limbs reps × Pass) × LogicalHashState limbs reps) :
    (fixedRuntime digests secret (.inl t)).run st =
      (fun r => (r.1.1, (st.1.1, r.1.2), r.2)) <$> (simulateQ (InnerDigestLogical.fixedDigest digests)
        ((InnerDigestSigning.impl (drawSignature secret) t).run st.1.2)).run st.2 := by
  have h : ((DerivedAuxiliary.inlineImpl auxImpl (.inl t))).run st.1.1 =
      (StateT.lift ((SignedSpec limbs reps).query t) : StateT (AuxState limbs reps)
        (OracleComp (SignedSpec limbs reps)) _).run st.1.1 := rfl
  change (fun r => (r.1.1, r.1.2, r.2)) <$> (simulateQ (InnerDigestLogical.fixedDigest digests)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (simulateQ (InnerDigestSigning.impl (drawSignature secret))
        ((DerivedAuxiliary.inlineImpl auxImpl (.inl t)).run st.1.1)).run st.1.2)).run st.2 = _
  simp only [h, StateT.run_lift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

private theorem fixedRuntime_aux (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (t : (AuxSpec limbs reps).Domain) (st : (AuxState limbs reps × Pass) × LogicalHashState limbs reps) :
    (fixedRuntime digests secret (.inr t)).run st =
      (fun z => (z.1, (z.2, st.1.2), st.2)) <$> (auxImpl t).run st.1.1 := by
  change (fun r => (r.1.1, r.1.2, r.2)) <$> (simulateQ (InnerDigestLogical.fixedDigest digests)
      ((fun r => (r.1.1, r.1.2, r.2)) <$> (simulateQ (InnerDigestSigning.impl (drawSignature secret))
        (liftComp ((auxImpl t).run st.1.1) (SignedSpec limbs reps))).run st.1.2)).run st.2 = _
  rw [signerCoins]
  simp only [Functor.map_map, simulateQ_map, StateT.run_map, InnerDigestLogical.fixedDigest_coins]

private theorem fixedRuntime_hash (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (t : (InnerSpec ByteArray (BindingTail limbs reps)).Domain)
    (st : (AuxState limbs reps × Pass) × LogicalHashState limbs reps) :
    (fixedRuntime digests secret (.inl (.inl t))).run st =
      (fun r => (r.1, st.1, r.2)) <$> (InnerDigestLogical.fixedDigest digests t).run st.2 := by
  rw [fixedRuntime_base]
  have he : ((InnerDigestSigning.impl (drawSignature secret) (.inl t)).run st.1.2) =
      (StateT.lift ((InnerSpec ByteArray (BindingTail limbs reps)).query t) : StateT Pass
        (OracleComp (InnerSpec ByteArray (BindingTail limbs reps))) _).run st.1.2 := rfl
  simp only [he, StateT.run_lift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind,
    StateT.run_pure, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  rfl

private theorem fixedRuntime_sign (digests : ByteArray → BindingDigest) (secret : P256Scalar) (msg : ByteArray)
    (st : (AuxState limbs reps × Pass) × LogicalHashState limbs reps) :
    (fixedRuntime digests secret (.inl (.inr msg))).run st =
      (fun reply => (reply, (st.1.1, Signing.advanceLog st.1.2 msg reply),
        Function.update st.2.1 (digests msg) (some msg), st.2.2)) <$> drawSignature secret (digests msg) := by
  rw [fixedRuntime_base]
  have he : (InnerDigestSigning.impl (drawSignature secret) (.inr msg)).run st.1.2 =
      ((liftM ((InnerSpec ByteArray (BindingTail limbs reps)).query (.inl (.inr msg))) :
        OracleComp (InnerSpec ByteArray (BindingTail limbs reps)) BindingDigest) >>= fun digest =>
        liftComp (drawSignature secret digest) (InnerSpec ByteArray (BindingTail limbs reps)) >>= fun reply =>
          pure (reply, Signing.advanceLog st.1.2 msg reply)) := rfl
  simp only [he, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, StateT.run_bind, StateT.run_pure,
    InnerDigestLogical.fixedDigest_coins]
  rw [InnerDigestLogical.fixedDigest_inner (Tail := BindingTail limbs reps) digests msg st.2]
  simp only [pure_bind, map_eq_bind_pure_comp, bind_assoc, Function.comp_apply]
  rfl

private theorem forwardedRuntime_step (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (t : (Source limbs reps).Domain) (s : State limbs reps × NativeState limbs reps) :
    (forwardedRuntime digests secret t).run s =
      (fun z => (z.1.1, z.1.2, z.2)) <$> (simulateQ (nativeRuntime digests secret)
        ((forwardImpl digests t).run s.1)).run s.2 := rfl

private theorem nativeRuntime_base (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (t : (Socket.TwoSpec LogicalDeviceKey BindingDigest (DeviceDerivationAddress limbs reps) FieldWord).Domain)
    (st : NativeState limbs reps) : (nativeRuntime digests secret (.inl t)).run st =
      (fun r => (r.1, st.1, r.2)) <$> (Socket.twoImpl t).run st.2 := rfl

private theorem nativeRuntime_scalar (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (key : ScalarKey) (st : NativeState limbs reps) : (nativeRuntime digests secret (.inr (.inl key))).run st =
      (fun r => (bbsScalarView r.1, (st.1.1, r.2), st.2)) <$> (Socket.roStep key).run st.1.2 := by
  simp [nativeRuntime, DerivedAuxiliary.separateDerived, DerivedAuxiliary.separateImpl,
    DerivedAuxiliary.liveSignedAux, StateT.run, Functor.map_map]

private theorem nativeRuntime_sign (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (msg : ByteArray) (st : NativeState limbs reps) : (nativeRuntime digests secret (.inr (.inr msg))).run st =
      (fun reply => (reply, (Signing.advanceLog st.1.1 msg reply, st.1.2), st.2)) <$> drawSignature secret (digests msg) := by
  simp [nativeRuntime, DerivedAuxiliary.separateDerived, DerivedAuxiliary.separateImpl,
    DerivedAuxiliary.liveSignedAux, StateT.run, Functor.map_map, drawSignature]

private def targetRead (t : (Target limbs reps).Domain) : OracleComp (Target limbs reps) ((Target limbs reps).Range t) :=
  (Target limbs reps).query t

private theorem targetMapped {B : Type} (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (t : (Target limbs reps).Domain) (f : (Target limbs reps).Range t → B) (st : NativeState limbs reps) :
    (simulateQ (nativeRuntime digests secret) (f <$> targetRead t)).run st =
      (fun z => (f z.1, z.2)) <$> (nativeRuntime digests secret t).run st := by
  simp only [targetRead, simulateQ_map, simulateQ_spec_query, StateT.run_map]

private theorem fixedRuntime_project (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (t : (Source limbs reps).Domain) (s : State limbs reps × NativeState limbs reps) :
    Prod.map id projectRuntime <$> (forwardedRuntime digests secret t).run s =
      (fixedRuntime digests secret t).run (projectRuntime s) := by
  rw [forwardedRuntime_step]
  rcases t with (((n | msg) | ⟨digest, tail⟩) | msg) | (key | derivation)
  · rw [fixedRuntime_hash, InnerDigestLogical.fixedDigest_coin]
    have he : (forwardImpl digests (.inl (.inl (.inl (.inl n))))).run s.1 =
        (fun a => (a, s.1)) <$> targetRead (limbs := limbs) (reps := reps) (.inl (.inl (.inl n))) := rfl
    rw [he, targetMapped, nativeRuntime_base, Socket.Derived.twoImpl_run_coin]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map, id_eq]
  · rw [fixedRuntime_hash, InnerDigestLogical.fixedDigest_inner]
    have he : (forwardImpl digests (.inl (.inl (.inl (.inr msg))))).run s.1 =
        pure (digests msg, Function.update s.1.1 (digests msg) (some msg), s.1.2) := rfl
    rw [he]
    simp only [simulateQ_pure, StateT.run_pure, map_pure, Prod.map, id_eq, projectRuntime]
  · rw [fixedRuntime_hash]
    cases ho : s.1.1 digest with
    | none =>
      have he : (forwardImpl digests (.inl (.inl (.inr (digest, tail))))).run s.1 =
          liftComp ((fun z => (z.1, s.1.1, z.2)) <$> (roStep (digest, tail)).run s.1.2) (Target limbs reps) := by
        change (match s.1.1 digest with | some _ => _ | none => _) = _
        rw [ho]
      rw [he, nativeCoins, InnerDigestLogical.fixedDigest_blind _ _ _ (by exact ho)]
      simp only [Functor.map_map, Prod.map, id_eq, projectRuntime]
    | some msg =>
      have he : (forwardImpl digests (.inl (.inl (.inr (digest, tail))))).run s.1 =
          (fun a => (a, s.1)) <$> targetRead (limbs := limbs) (reps := reps)
            (.inl (.inl (.inr (packedKey (msg, tail))))) := by
        change (match s.1.1 digest with | some _ => _ | none => _) = _
        rw [ho]
        rfl
      rw [he, targetMapped, nativeRuntime_base, Socket.Derived.twoImpl_run_root,
        InnerDigestLogical.fixedDigest_owned _ _ _ _ (by exact ho)]
      simp only [projectRuntime]
      rw [← roStep_pullback (packedKey (limbs := limbs) (reps := reps)) (msg, tail) s.2.2.1]
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map, id_eq, projectRuntime]
  · rw [fixedRuntime_sign, forwardSigning]
    change _ <$> (_ <$> (simulateQ (nativeRuntime digests secret)
      ((fun reply => (reply, Function.update s.1.1 (digests msg) (some msg), s.1.2)) <$>
        targetRead (limbs := limbs) (reps := reps) (.inr (.inr msg)))).run s.2) = _
    rw [targetMapped, nativeRuntime_sign]
    simp only [Functor.map_map, Prod.map, id_eq, projectRuntime]
  · rw [fixedRuntime_aux]
    have he : (forwardImpl digests (.inr (.inl key))).run s.1 =
        (fun a => (a, s.1)) <$> targetRead (limbs := limbs) (reps := reps) (.inr (.inl key)) := rfl
    rw [he, targetMapped, nativeRuntime_scalar]
    simp only [auxImpl, StateT.run, Functor.map_map, Prod.map, id_eq, projectRuntime]
  · rw [fixedRuntime_aux]
    have he : (forwardImpl digests (.inr (.inr derivation))).run s.1 =
        (fun a => (a, s.1)) <$> targetRead (limbs := limbs) (reps := reps) (.inl (.inr derivation)) := rfl
    rw [he, targetMapped, nativeRuntime_base, Socket.Derived.twoImpl_run_deriv]
    simp only [auxImpl, StateT.run, map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, Prod.map, id_eq, projectRuntime]

private noncomputable def compileSigned (secret : P256Scalar) (P : OracleComp (Source limbs reps) Out) :
    OracleComp (InnerSpec ByteArray (BindingTail limbs reps)) ((Out × AuxState limbs reps) × Pass) :=
  InnerDigestSigning.withSigner (drawSignature secret) (DerivedAuxiliary.inline auxImpl P initialAux) (0, [])

private theorem compileSigned_fixed (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp (Source limbs reps) Out) :
    simulateQ (Signing.Table.fixed digests) (InnerDigestLogical.withDigest (compileSigned secret P)) =
      (fun z => ((z.1, (z.2.1.2, z.2.2.2)), z.2.1.1)) <$>
        (simulateQ (nativeRuntime digests secret) (forward digests P)).run initialRuntime := by
  rw [InnerDigestLogical.withDigest_fixedRun]
  unfold compileSigned InnerDigestSigning.withSigner DerivedAuxiliary.inline
  rw [composeState_run (DerivedAuxiliary.inlineImpl auxImpl) (InnerDigestSigning.impl (drawSignature secret))]
  change Prod.fst <$> (simulateQ (InnerDigestLogical.fixedDigest digests)
    ((fun r => ((r.1, r.2.1), r.2.2)) <$> (simulateQ (compiledSigner secret) P).run (initialAux, (0, [])))).run _ = _
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  rw [composeState_run (compiledSigner secret) (InnerDigestLogical.fixedDigest digests), Functor.map_map]
  have he := map_run_simulateQ_eq_of_query_map_eq (forwardedRuntime digests secret) (fixedRuntime digests secret)
    projectRuntime (fixedRuntime_project digests secret) P (initialRoute, initialRuntime)
  change _ <$> (simulateQ (fixedRuntime digests secret) P).run (projectRuntime (initialRoute, initialRuntime)) = _
  rw [← he, Functor.map_map]
  unfold forward
  simp only [simulateQ_map, StateT.run_map, Functor.map_map]
  rw [composeState_run (forwardImpl digests) (nativeRuntime digests secret), Functor.map_map]
  rfl

/-- With one fixed message table, the complete raw signed verifier is exactly
its forwarded native-port run, including the chronological signing log. -/
theorem signedProgram_fixed_forward (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp (Source limbs reps) Out) (scalarKey : Fin 3 → Out → ScalarKey)
    (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) :
    simulateQ (Signing.Table.fixed digests) (InnerDigestLogical.withDigest (signedProgram secret P scalarKey message tail)) =
      (fun z => ((z.1, (z.2.1.2, z.2.2.2)), z.2.1.1)) <$>
        (simulateQ (nativeRuntime digests secret) (forward digests (withVerifier P scalarKey message tail))).run initialRuntime :=
  compileSigned_fixed digests secret (withVerifier P scalarKey message tail)


/-- The suffix after translating the prover. Its binding read is an ordinary
logical root call and all derived addresses use that actual answer. -/
noncomputable def withForwardedVerifier (digests : ByteArray → BindingDigest)
    (P : OracleComp (Source limbs reps) Out) (scalarKey : Fin 3 → Out → ScalarKey)
    (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) :
    OracleComp (Target limbs reps) (Observation Out limbs reps) := do
  let o ← forward digests P
  let scalar ← seqFin (fun i => targetRead (.inr (.inl (scalarKey i o))))
  let r ← targetRead (.inl (.inl (.inr (packedKey (message o, tail o)))))
  let words ← Finset.univ.toList.mapM fun i : DeviceDerivationAddress limbs reps => targetRead (.inl (.inr (r, i)))
  pure ⟨o, scalar, digests (message o), r, fun i => words.getD (@List.idxOf (DeviceDerivationAddress limbs reps) instBEqOfDecidableEq i Finset.univ.toList) default⟩

private theorem forwardScalarSuffix {n : Nat} (digests : ByteArray → BindingDigest) (keys : Fin n → ScalarKey)
    (s : State limbs reps) :
    (simulateQ (forwardImpl digests) (seqFin (fun i => query (t := .inr (.inl (keys i)))))).run s =
      (fun a => (a, s)) <$> seqFin (fun i => targetRead (limbs := limbs) (reps := reps) (.inr (.inl (keys i)))) := by
  induction n with
  | zero => simp [seqFin]
  | succ n ih =>
    simp only [seqFin, query, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have he : (forwardImpl digests (.inr (.inl (keys 0)))).run s =
        (fun a => (a, s)) <$> targetRead (limbs := limbs) (reps := reps) (.inr (.inl (keys 0))) := rfl
    rw [he]
    simp only [map_bind, bind_map_left]
    apply bind_congr
    intro a
    have rest := ih (fun i => keys i.succ)
    unfold query at rest
    rw [rest]
    simp only [bind_map_left, simulateQ_pure, StateT.run_pure, map_pure]

private theorem forwardDerivationSuffix (digests : ByteArray → BindingDigest) (r : BindingDigest)
    (indices : List (DeviceDerivationAddress limbs reps)) (s : State limbs reps) :
    (simulateQ (forwardImpl digests) (indices.mapM fun i => query (t := .inr (.inr (r, i))))).run s =
      (fun a => (a, s)) <$> indices.mapM fun i => targetRead (limbs := limbs) (reps := reps) (.inl (.inr (r, i))) := by
  induction indices with
  | nil => simp
  | cons i indices ih =>
    simp only [List.mapM_cons, query, simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have he : (forwardImpl digests (.inr (.inr (r, i)))).run s =
        (fun a => (a, s)) <$> targetRead (limbs := limbs) (reps := reps) (.inl (.inr (r, i))) := rfl
    rw [he]
    simp only [map_bind, bind_map_left]
    apply bind_congr
    intro a
    unfold query at ih
    rw [ih]
    simp only [bind_map_left, simulateQ_pure, StateT.run_pure, map_pure]

/-- An uncached verifier message registers its owner before the binding read.
The forwarding game therefore always sends the verifier's root request to the
canonical logical key, even following a raw digest collision. -/
theorem forward_withVerifier (digests : ByteArray → BindingDigest)
    (P : OracleComp (Source limbs reps) Out) (scalarKey : Fin 3 → Out → ScalarKey)
    (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) :
    forward digests (withVerifier P scalarKey message tail) = withForwardedVerifier digests P scalarKey message tail := by
  unfold withVerifier withForwardedVerifier forward
  simp only [simulateQ_bind, StateT.run_bind, map_bind, bind_map_left]
  apply bind_congr
  intro z
  have digestRead : (forwardImpl digests (.inl (.inl (.inl (.inr (message z.1)))))).run z.2 =
      pure (digests (message z.1), Function.update z.2.1 (digests (message z.1)) (some (message z.1)), z.2.2) := rfl
  let s : State limbs reps := (Function.update z.2.1 (digests (message z.1)) (some (message z.1)), z.2.2)
  have rootRead : (forwardImpl digests (.inl (.inl (.inr (digests (message z.1), tail z.1))))).run s =
      (fun a => (a, s)) <$> targetRead (limbs := limbs) (reps := reps) (.inl (.inl (.inr (packedKey (message z.1, tail z.1))))) := by
    change (match s.1 (digests (message z.1)) with | some _ => _ | none => _) = _
    have h : s.1 (digests (message z.1)) = some (message z.1) := by simp [s]
    rw [h]
    rfl
  rw [forwardScalarSuffix]
  simp only [bind_map_left, query, simulateQ_spec_query, digestRead, pure_bind]
  apply bind_congr
  intro a
  change (forwardImpl digests (.inl (.inl (.inr (digests (message z.1), tail z.1))))).run s >>= _ = _
  rw [rootRead, bind_map_left]
  apply bind_congr
  intro r
  have deriv := forwardDerivationSuffix digests r (Finset.univ.toList) s
  unfold query at deriv
  rw [deriv]
  simp only [bind_map_left, simulateQ_pure, StateT.run_pure, map_pure]


private abbrev WireBase (limbs reps : Nat) := Socket.TwoSpec LogicalDeviceKey BindingDigest
  (DeviceDerivationAddress limbs reps) FieldWord

private theorem scalarReads_lift {n : Nat} (keys : Fin n → ScalarKey) :
    liftComp (seqFin (fun i => ((DerivedAuxiliary.SignedAuxSpec ScalarKey P256Scalar ByteArray).query (.inl (keys i)) :
      OracleComp (DerivedAuxiliary.SignedAuxSpec ScalarKey P256Scalar ByteArray) Nat))) (Target limbs reps) =
        seqFin (fun i => targetRead (limbs := limbs) (reps := reps) (.inr (.inl (keys i)))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [seqFin, liftComp_bind, liftComp_liftM_query, liftComp_pure]
    change targetRead (.inr (.inl (keys 0))) >>= _ = _
    apply bind_congr
    intro scalar
    rw [ih (fun i => keys i.succ)]

private theorem derivationReads_lift (r : BindingDigest) (indices : List (DeviceDerivationAddress limbs reps)) :
    liftComp (Socket.Derived.derivs (H := LogicalDeviceKey) (SubI := FieldWord) r indices) (Target limbs reps) =
      indices.mapM fun i => targetRead (limbs := limbs) (reps := reps) (.inl (.inr (r, i))) := by
  induction indices with
  | nil => rfl
  | cons i indices ih =>
    simp only [Socket.Derived.derivs, List.mapM_cons, liftComp_bind, liftComp_liftM_query, liftComp_pure] at ih ⊢
    change targetRead (.inl (.inr (r, i))) >>= _ = _
    exact bind_congr fun _ => by rw [ih]

private noncomputable def standardSuffix (digests : ByteArray → BindingDigest)
    (P : OracleComp (Target limbs reps) Out) (scalarKey : Fin 3 → Out → ScalarKey)
    (message : Out → ByteArray) (rootKey : Out → LogicalDeviceKey) :
    OracleComp (Target limbs reps) (Observation Out limbs reps) := do
  let (o, scalars) ← DerivedAuxiliary.withScalarSuffix scalarKey P
  let (r, words) ← liftComp (Socket.Derived.verBody (I := DeviceDerivationAddress limbs reps) (SubI := FieldWord)
    (rootKey o)) (Target limbs reps)
  pure ⟨o, scalars, digests (message o), r, words⟩

private theorem withForwardedVerifier_standard (digests : ByteArray → BindingDigest)
    (P : OracleComp (Source limbs reps) Out) (scalarKey : Fin 3 → Out → ScalarKey)
    (message : Out → ByteArray) (tail : Out → BindingTail limbs reps) :
    withForwardedVerifier digests P scalarKey message tail =
      standardSuffix digests (forward digests P) scalarKey message (fun o => packedKey (message o, tail o)) := by
  unfold withForwardedVerifier standardSuffix DerivedAuxiliary.withScalarSuffix DerivedAuxiliary.scalarSuffix
  simp only [bind_assoc, liftComp_map, scalarReads_lift, bind_map_left]
  apply bind_congr
  intro o
  apply bind_congr
  intro scalars
  simp only [Socket.Derived.verBody, liftComp_bind, liftComp_liftM_query, derivationReads_lift,
    liftComp_pure, bind_assoc, pure_bind]
  rfl

private theorem nativeRun_base {B : Type} (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (p : OracleComp (WireBase limbs reps) B) (s : NativeState limbs reps) :
    (simulateQ (nativeRuntime digests secret) (liftComp p (Target limbs reps))).run s =
      (fun r => (r.1, s.1, r.2)) <$> (simulateQ Socket.twoImpl p).run s.2 := by
  induction p using OracleComp.inductionOn generalizing s with
  | pure _ => simp
  | query_bind t next ih =>
    have hLift : liftComp (liftM ((WireBase limbs reps).query t) : OracleComp (WireBase limbs reps) _)
        (Target limbs reps) = targetRead (.inl t) := by
      rw [liftComp_liftM_query]
      rcases t with (n | key) | derivation <;> rfl
    rw [liftComp_bind, hLift]
    simp only [targetRead, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    change ((nativeRuntime digests secret (.inl t)).run s >>= _) = _
    rw [nativeRuntime_base]
    let step : ProbComp ((WireBase limbs reps).Range t × Cache LogicalDeviceKey BindingDigest ×
        Cache (DerivationKey limbs reps) FieldWord) := (Socket.twoImpl t).run s.2
    let ins := fun (r : (WireBase limbs reps).Range t × Cache LogicalDeviceKey BindingDigest ×
        Cache (DerivationKey limbs reps) FieldWord) => (r.1, s.1, r.2)
    change ((ins <$> step) >>= _) = (step >>= _)
    rw [bind_map_left ins step]
    exact bind_congr fun r => ih r.1 (s.1, r.2)

/-- Read the native root and the raw derivation row at a fixed message table,
then pass the original successful signing log to the score. -/
def fixedRawScore (digests : ByteArray → BindingDigest) (message : Out → ByteArray)
    (score : Observation Out limbs reps → Signing.Log P256Scalar ByteArray → Bool) :
    DerivedAuxiliary.RawSignedScore ScalarKey BindingDigest (DeviceDerivationAddress limbs reps)
      FieldWord P256Scalar ByteArray Out 3 := fun z => match z.2 with
  | [] => false
  | (r, words) :: _ => score ⟨z.1.1.1, z.1.1.2, digests (message z.1.1.1), r, words⟩ z.1.2.1.2

/-- The scored logical original at a fixed digest table is exactly the
baseline separate-oracle verifier on the forwarded prover. Its binding key
is the original logical pair and its original successful signing log is the
same as in the direct physical-signing run. -/
theorem scoredFixed_eq_baseline (digests : ByteArray → BindingDigest) (secret : P256Scalar)
    (P : OracleComp (Source limbs reps) Out) (scalarKey : Fin 3 → Out → ScalarKey)
    (message : Out → ByteArray) (tail : Out → BindingTail limbs reps)
    (score : Observation Out limbs reps → Signing.Log P256Scalar ByteArray → Bool) :
    (fun z => score z.1.1 z.2.2) <$> simulateQ (Signing.Table.fixed digests)
      (InnerDigestLogical.withDigest (signedProgram secret P scalarKey message tail)) =
      Signing.deviceRun p256XModOrder p256Generator (InnerDigestSigning.p256Representative ∘ digests) secret
        (DerivedAuxiliary.separateSignedVerify scalarKey (fun o => packedKey (message o, tail o))
          (forward digests P) (fixedRawScore digests message score)) := by
  rw [signedProgram_fixed_forward, forward_withVerifier, withForwardedVerifier_standard, Functor.map_map,
    DerivedAuxiliary.separateSignedVerify_live]
  unfold standardSuffix DerivedAuxiliary.originalExperiment
  simp only [simulateQ_bind, StateT.run_bind, List.mapM_cons, List.mapM_nil, map_bind]
  apply bind_congr
  rintro ⟨⟨o, scalars⟩, st⟩
  simp only [nativeRun_base, bind_map_left, simulateQ_pure, StateT.run_pure, pure_bind, map_pure, bind_assoc]
  rfl

end Fixed
end DeviceBinding.InnerDigestNative
