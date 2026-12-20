-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DerivedSignedVerify
import DeviceBinding.NativeRawTuple
import Socket.Proofs.Unforge.Main

namespace DeviceBinding.DerivedAuxiliary

open OracleComp OracleSpec ENNReal Socket Star

set_option exponentiation.threshold 1024

variable {ScalarKey H Root Index Word F Msg Out Device Pad Point : Type}
variable [DecidableEq ScalarKey] [DecidableEq H] [DecidableEq Root] [DecidableEq Index]
variable [Fintype Root] [Fintype Index] [SampleableType Root] [SampleableType Word] [Inhabited Word]

/-- Three scalar ports followed by the device port, in verifier order. -/
def mixedKeys (scalarKey : Fin 3 → Out → ScalarKey) (rootKey : Out → H) :
    Fin 4 → Out → ScalarKey ⊕ H :=
  Fin.lastCases (Sum.inr ∘ rootKey) (fun i => Sum.inl ∘ scalarKey i)

/-- The bridge scores the same three scalar replies, projected device reply and
original signing log as ordinary native verification. -/
def nativeScore (e : Root × (Index → Word) ≃ Device × Pad)
    (accept : Out → Signing.Log F Msg → (Fin 4 → Nat ⊕ Device) → Bool) :
    RawSignedScore ScalarKey Root Index Word F Msg Out 3 :=
  fun z => match z.2 with
    | [] => false
    | answer :: _ => accept z.1.1.1 z.1.2.1.2
        (Fin.lastCases (.inr (e answer).1) (fun i => .inl (z.1.1.2 i)))

omit [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Inhabited Word] in
private theorem targetScalar_read
    (tab : Nat × Msg → Option (Signing.Signature F)) (key : ScalarKey)
    (st : SignedAuxState ScalarKey F Msg × Cache H (Root × (Index → Word))) :
    ((separateImpl Socket.roImpl (fixedSignedAux tab) (.inr (.inl key)) :
      StateT _ ProbComp Nat).run st) =
      (fun z => (bbsScalarView z.1, (st.1.1, z.2), st.2)) <$> (Socket.roStep key).run st.1.2 := by
  simp [separateImpl, fixedSignedAux, StateT.run, Functor.map_map]

omit [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Inhabited Word] in
private theorem targetScalarLifted_read
    (tab : Nat × Msg → Option (Signing.Signature F)) (key : ScalarKey)
    (st : SignedAuxState ScalarKey F Msg × Cache H (Root × (Index → Word))) :
    (simulateQ (separateImpl Socket.roImpl (fixedSignedAux tab))
      (liftComp (liftM ((SignedAuxSpec ScalarKey F Msg).query (.inl key)) :
        OracleComp (SignedAuxSpec ScalarKey F Msg) Nat)
        (Target H Root Index Word (SignedAuxSpec ScalarKey F Msg)))).run st =
      (fun z => (bbsScalarView z.1, (st.1.1, z.2), st.2)) <$> (Socket.roStep key).run st.1.2 := by
  change (simulateQ (separateImpl Socket.roImpl (fixedSignedAux tab))
    (liftM ((Target H Root Index Word (SignedAuxSpec ScalarKey F Msg)).query (.inr (.inl key))))).run
      st = _
  rw [simulateQ_spec_query, targetScalar_read]

omit [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Inhabited Word] in
private theorem nativeScalar_read (key : ScalarKey)
    (st : NativeMixedCache ScalarKey H (Root × (Index → Word))) :
    (simulateQ nativeMixedImpl (askNativeMixed (.inl key))).run st =
      (fun z => (Sum.inl (bbsScalarView z.1), z.2, st.2)) <$> (Socket.roStep key).run st.1 := by
  rw [askNativeMixed, simulateQ_map, StateT.run_map, simulateQ_spec_query]
  simp [nativeMixedImpl, StateT.run, Functor.map_map]

omit [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Inhabited Word] in
private theorem nativeRoot_read (key : H)
    (st : NativeMixedCache ScalarKey H (Root × (Index → Word))) :
    (simulateQ nativeMixedImpl (askNativeMixed (.inr key))).run st =
      (fun z => (Sum.inr z.1, st.1, z.2)) <$> (Socket.roStep key).run st.2 := by
  rw [askNativeMixed, simulateQ_map, StateT.run_map, simulateQ_spec_query]
  simp [nativeMixedImpl, StateT.run, Functor.map_map]

omit [DecidableEq ScalarKey] [DecidableEq Root] [DecidableEq Index] [Fintype Root] [Inhabited Word] in
private theorem tupleSingleton_read (key : H) (st : Cache H (Root × (Index → Word))) :
    (List.mapM (Socket.roStep (D := H) (R := Root × (Index → Word))) [key]).run st =
      (fun z => ([z.1], z.2)) <$> (Socket.roStep key).run st := by
  simp only [List.mapM_cons, List.mapM_nil, pure_bind, StateT.run_bind, StateT.run_pure]
  rw [map_eq_bind_pure_comp]
  rfl

omit [Fintype Root] in
/-- At each fixed addressed signing table, the target experiment has the
native verifier's scan and the identical original log. -/
theorem tupleNativeVerify_fixed
    (e : Root × (Index → Word) ≃ Device × Pad)
    (scalarKey : Fin 3 → Out → ScalarKey) (rootKey : Out → H)
    (p : OracleComp (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)) Out)
    (accept : Out → Signing.Log F Msg → (Fin 4 → Nat ⊕ Device) → Bool)
    (tab : Nat × Msg → Option (Signing.Signature F)) :
    (nativeScore e accept) <$> tupleExperiment (fun z => [rootKey z.1.1]) (fixedSignedAux tab)
        (withScalarSuffix scalarKey p) emptySignedAuxState =
      Signing.fixedNativeSignedVerify (mixedKeys scalarKey rootKey)
        (Signing.reorderRawTuple (forward p)) tab
        (fun o log a => accept o log (fun i => Signing.projectRawTupleReply e (a i))) := by
  rw [Signing.fixedNativeRawVerify_eq_aux]
  have he : (Signing.fixedRawTupleRuntime tab :
    QueryImpl (Target H Root Index Word (SignedAuxSpec ScalarKey F Msg))
      (StateT (SignedAuxState ScalarKey F Msg × Cache H (Root × (Index → Word))) ProbComp)) =
    separateImpl Socket.roImpl (fixedSignedAux tab) := by
    funext t st
    rcases t with t | (key | msg) <;> rfl
  rw [he]
  unfold tupleExperiment withScalarSuffix
  rw [forward_bind_aux]
  simp only [simulateQ_bind, StateT.run_bind, map_bind, bind_assoc]
  refine bind_congr fun z => ?_
  have k0 : mixedKeys scalarKey rootKey 0 z.1 = .inl (scalarKey 0 z.1) := rfl
  have k1 : mixedKeys scalarKey rootKey (Fin.succ 0) z.1 = .inl (scalarKey (Fin.succ 0) z.1) := rfl
  have k2 : mixedKeys scalarKey rootKey (Fin.succ 0).succ z.1 =
      .inl (scalarKey (Fin.succ 0).succ z.1) := rfl
  have k3 : mixedKeys scalarKey rootKey (Fin.succ 0).succ.succ z.1 =
      .inr (rootKey z.1) := rfl
  simp only [scalarSuffix, seqFin, liftComp_bind, liftComp_pure, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, map_bind, map_pure, pure_bind]
  simp only [k0, k1, k2, k3, nativeScalar_read, nativeRoot_read, tupleSingleton_read,
    nativeScore, bind_map_left, bind_assoc, pure_bind]
  rw [targetScalarLifted_read tab (scalarKey 0 z.1) z.2, bind_map_left]
  refine bind_congr fun a => ?_
  rw [targetScalarLifted_read tab (scalarKey (Fin.succ 0) z.1) ((z.2.1.1, a.2), z.2.2), bind_map_left]
  refine bind_congr fun b => ?_
  rw [targetScalarLifted_read tab (scalarKey (Fin.succ 0).succ z.1) ((z.2.1.1, b.2), z.2.2), bind_map_left]
  refine bind_congr fun c => ?_
  refine bind_congr fun rd => ?_
  congr 2
  funext i
  fin_cases i <;> rfl


section Average

variable [DecidableEq Msg] [Field F] [Fintype F] [AddCommGroup Point] [Module F Point]
variable (xModOrder : Point → F) (G : Point) (hash : Msg → F) (secret : F)

/-- Average a uniform event bound through a shared setup draw. -/
theorem scoreBind_le_add {A : Type} (setup : ProbComp A)
    (left right : A → ProbComp Bool) (gap : ℝ≥0∞)
    (h : ∀ a ∈ support setup,
      Pr{let b ← (left a)}[b = true] ≤ Pr{let b ← (right a)}[b = true] + gap) :
    Pr{let b ← (setup >>= left)}[b = true] ≤ Pr{let b ← (setup >>= right)}[b = true] + gap := by
  have he := Socket.prEvent_bind_le_add3 setup left right (fun _ => pure false)
    (· = true) (· = true) (· = true) gap (fun a ha => by simpa using h a ha)
  rw [(EvalDistEq.bind_const setup (pure false)).prEvent_eq] at he
  simpa using he

/-- Average a per-table hop using the union of the two adaptive programs'
reachable signing addresses. This uses the real signer for both programs. -/
theorem signedTableHop
    (left right : OracleComp (Signing.Table.ReplySpec F Msg) Bool) (gap : ℝ≥0∞)
    (h : ∀ tab, Pr{let b ← simulateQ (Signing.Table.fixed tab) left}[b = true] ≤
      Pr{let b ← simulateQ (Signing.Table.fixed tab) right}[b = true] + gap) :
    Pr{let b ← Signing.deviceRun xModOrder G hash secret left}[b = true] ≤
      Pr{let b ← Signing.deviceRun xModOrder G hash secret right}[b = true] + gap := by
  obtain ⟨kl, hl⟩ := Signing.Table.finiteKeys left
  obtain ⟨kr, hr⟩ := Signing.Table.finiteKeys right
  let keys := kl ++ kr
  have hl' : IsQueryBoundP left (fun t => Signing.Table.outside keys t = true) 0 :=
    IsQueryBoundP.of_imp (fun t => by cases t <;> simp [keys, Signing.Table.outside]; tauto) hl
  have hr' : IsQueryBoundP right (fun t => Signing.Table.outside keys t = true) 0 :=
    IsQueryBoundP.of_imp (fun t => by cases t <;> simp [keys, Signing.Table.outside]) hr
  let draw := Signing.Table.drawAt xModOrder G hash secret
  rw [Signing.deviceRun, Signing.Table.live_output, Signing.deviceRun, Signing.Table.live_output,
    ← (Signing.Table.fixedTable draw left keys none hl').prEvent_eq,
    ← (Signing.Table.fixedTable draw right keys none hr').prEvent_eq]
  exact scoreBind_le_add _ _ _ gap (fun c _ => h (fun k => (c k).getD none))

/-- The scored physical source game is at most the typed native verification
of the forwarded adversary plus the fresh-root collision and prequery term. -/
theorem separateNativeVerify_le [SampleableType Device] [SampleableType Pad]
    (e : Root × (Index → Word) ≃ Device × Pad)
    (scalarKey : Fin 3 → Out → ScalarKey) (rootKey : Out → H)
    (p : OracleComp (Source H Root Index Word (SignedAuxSpec ScalarKey F Msg)) Out)
    (accept : Out → Signing.Log F Msg → (Fin 4 → Nat ⊕ Device) → Bool)
    (qH qG : ℕ)
    (hH : IsQueryBoundP p (fun t => baseCost rootCost t = true) qH)
    (hG : IsQueryBoundP p (fun t => baseCost derivationCost t = true) qG) :
    Pr{let b ← (Signing.deviceRun xModOrder G hash secret
      (separateSignedVerify scalarKey rootKey p (nativeScore e accept)))}[b = true] ≤
      Pr{let b ← (Signing.deviceRun xModOrder G hash secret
        (Signing.nativeSignedVerify (mixedKeys scalarKey rootKey) (Signing.restoreRawTuple e (forward p)) accept))}[
        b = true] +
      ((qH + 1) * (qH + 1 + qG) : ℝ≥0∞) / Fintype.card Root := by
  let raw := Signing.nativeSignedVerify (mixedKeys scalarKey rootKey)
    (Signing.reorderRawTuple (forward p))
    (fun o log a => accept o log (fun i => Signing.projectRawTupleReply e (a i)))
  have he := Signing.liveNativeVerify_restoreRawTuple e (mixedKeys scalarKey rootKey)
    (forward p) accept xModOrder G hash secret
  rw [← he.prEvent_eq]
  refine signedTableHop xModOrder G hash secret _ raw _ ?_
  intro tab
  rw [separateSignedVerify_fixed, Signing.nativeSignedVerify_fixed, ← tupleNativeVerify_fixed]
  simp only [prEvent_norm]
  exact originalScore_le_tuple _ _ _ _ qH qG 1
    (withScalarSuffix_baseBudget scalarKey p rootCost qH hH)
    (withScalarSuffix_baseBudget scalarKey p derivationCost qG hG) (fun _ => by simp)
    (fun z => nativeScore e accept z = true)

end Average

end DeviceBinding.DerivedAuxiliary
