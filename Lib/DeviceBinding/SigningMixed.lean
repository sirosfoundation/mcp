-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedStar
import DeviceBinding.SigningPhysical

/-! # Native mixed decoration with a signing port

Native scalar and device queries use the existing mixed-oracle translation.
Signing queries retain their exact message and position. Only public lookups
are added by proof decoration and verification.
-/

namespace DeviceBinding.Signing

open OracleComp OracleSpec Star Socket

set_option exponentiation.threshold 1024

variable {ScalarKey DeviceKey Device F Msg Out A : Type}

abbrev NativeMixedWithSigner (ScalarKey DeviceKey Device F Msg : Type) :=
  NativeMixedSpec ScalarKey DeviceKey Device + (Msg →ₒ Option (Signature F))

abbrev PaddedMixedWithSigner (ScalarKey DeviceKey Device F Msg : Type) :=
  WithSigner (ScalarKey ⊕ DeviceKey) (FieldWord × Device) F Msg

private def paddedOpenImpl : QueryImpl (MixedSpec ScalarKey DeviceKey Device)
    (OracleComp (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg)) :=
  fun t => (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg).query (.inl t)

/-- Embed verifier lookups in the padded interface with signing still open. -/
def paddedOpen (P : OracleComp (MixedSpec ScalarKey DeviceKey Device) A) :
    OracleComp (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg) A :=
  simulateQ paddedOpenImpl P

/-- The existing public-oracle translation relays each signing query verbatim. -/
def translateSignedMixedImpl : QueryImpl (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg)
    (OracleComp (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg))
  | .inl t => paddedOpen (translateMixedImpl t)
  | .inr msg => (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg).query (.inr msg)

/-- Translate a native adaptive prover with its signing interface still open. -/
def translateSignedMixed (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out) :
    OracleComp (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg) Out :=
  simulateQ translateSignedMixedImpl P

@[simp] theorem translateSignedMixed_signing (message : Msg) :
    translateSignedMixed (liftM ((NativeMixedWithSigner ScalarKey DeviceKey Device F Msg).query (.inr message))) =
      (liftM ((PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg).query (.inr message)) :
        OracleComp (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg) _) := by
  rw [translateSignedMixed, simulateQ_spec_query]
  rfl

/-- As in the original decorator, collect actual common answers in verifier order. -/
def decorateSignedMixed {n : ℕ} (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out) :
    OracleComp (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg) (Out × (Fin n → FieldWord × Device)) := do
  let o ← translateSignedMixed P
  let replies ← paddedOpen (collectMixed fun i => key i o)
  pure (o, replies)

/-- Count a native scalar or device query, with signing calls charged separately. -/
def isSignedNativeMixedQuery (t : ((Nat ⊕ ScalarKey) ⊕ DeviceKey) ⊕ Msg) : Bool :=
  match t with
  | .inl q => isNativeMixedQuery q
  | .inr _ => false

private theorem paddedOpen_bound (P : OracleComp (MixedSpec ScalarKey DeviceKey Device) A)
    (predicate : (PaddedMixedWithSigner ScalarKey DeviceKey Device F Msg).Domain → Prop)
    [DecidablePred predicate] {n : ℕ}
    (hP : IsQueryBoundP P (fun t => predicate (.inl t)) n) :
    IsQueryBoundP (paddedOpen (F := F) P) predicate n := by
  refine IsQueryBoundP.simulateQ_of_step hP (fun t _ => ?_) (fun t ht => ?_)
  · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => (ht h).elim)

private theorem paddedOpen_noSigning (P : OracleComp (MixedSpec ScalarKey DeviceKey Device) A) :
    IsQueryBoundP (paddedOpen (Msg := Msg) (F := F) P) (fun t => t.isRight = true) 0 :=
  paddedOpen_bound (F := F) P (fun t => t.isRight = true) (IsQueryBoundP.of_imp (fun _ h => by cases h) (isQueryBoundP_false P 0))

private theorem translateSignedMixed_queryBound
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (q : ℕ) (hP : IsQueryBoundP P (fun t => isSignedNativeMixedQuery t = true) q) :
    IsQueryBoundP (translateSignedMixed P) (fun t => isChallenge t = true) q := by
  refine IsQueryBoundP.simulateQ_of_step hP (fun t ht => ?_) (fun t ht => ?_)
  · rcases t with ((n | s) | d) | msg
    · simp [isSignedNativeMixedQuery, isNativeMixedQuery] at ht
    · simp only [translateSignedMixedImpl, translateMixedImpl, askMixed, paddedOpen, simulateQ_map,
        simulateQ_spec_query, isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    · simp only [translateSignedMixedImpl, translateMixedImpl, askMixed, paddedOpen, simulateQ_map,
        simulateQ_spec_query, isQueryBoundP_map_iff]
      exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    · simp [isSignedNativeMixedQuery] at ht
  · rcases t with ((n | s) | d) | msg
    · simp only [translateSignedMixedImpl, translateMixedImpl, paddedOpen, simulateQ_spec_query]
      exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => by simp [isChallenge] at h)
    · simp [isSignedNativeMixedQuery, isNativeMixedQuery] at ht
    · simp [isSignedNativeMixedQuery, isNativeMixedQuery] at ht
    · exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => by simp [isChallenge] at h)

private theorem translateSignedMixed_signingBound
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (per : ℕ) (hP : IsQueryBoundP P (fun t => t.isRight = true) per) :
    IsQueryBoundP (translateSignedMixed P) (fun t => t.isRight = true) per := by
  refine IsQueryBoundP.simulateQ_of_step hP (fun t ht => ?_) (fun t ht => ?_)
  · cases t with
    | inl t => simp at ht
    | inr msg => exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · cases t with
    | inl t => exact paddedOpen_noSigning _
    | inr msg => simp at ht

/-- The padded prover spends one extra public lookup per slot, giving `q + 4` for four slots. -/
theorem decorateSignedMixed_queryBound {n : ℕ} (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (q : ℕ) (hP : IsQueryBoundP P (fun t => isSignedNativeMixedQuery t = true) q) :
    IsQueryBoundP (decorateSignedMixed key P) (fun t => isChallenge t = true) (q + n) := by
  unfold decorateSignedMixed
  refine isQueryBoundP_bind (translateSignedMixed_queryBound P q hP) (fun o _ => ?_)
  refine isQueryBoundP_bind (m := 0)
    (paddedOpen_bound (F := F) _ (fun t => isChallenge t = true) ?_)
    (fun _ _ => isQueryBoundP_pure _ _ 0)
  exact (isQueryBoundP_congr_pred (fun t => by cases t <;> simp [isChallenge])).mpr
    (collectMixed_queryBound (fun i => key i o))

/-- The decoration adds no signing query to the prover budget. -/
theorem decorateSignedMixed_signingBound {n : ℕ} (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (per : ℕ) (hP : IsQueryBoundP P (fun t => t.isRight = true) per) :
    IsQueryBoundP (decorateSignedMixed key P) (fun t => t.isRight = true) per := by
  unfold decorateSignedMixed
  rw [← Nat.add_zero per]
  refine isQueryBoundP_bind (translateSignedMixed_signingBound P per hP) (fun o _ => ?_)
  exact isQueryBoundP_bind (m := 0) (paddedOpen_noSigning (collectMixed (fun i => key i o)))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- Fixed native signing uses the same addressed table and chronological pass log. -/
def fixedNativeSignerImpl (tab : Nat × Msg → Option (Signature F)) :
    QueryImpl (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg)
      (StateT (PassLog F Msg) (OracleComp (NativeMixedSpec ScalarKey DeviceKey Device)))
  | .inl t => StateT.lift ((NativeMixedSpec ScalarKey DeviceKey Device).query t)
  | .inr msg => fun st => let v := tab (st.1, msg); pure (v, advanceLog st msg v)

/-- The native prover output and the original run's honest signing log. -/
def fixedNativeSignerProver (tab : Nat × Msg → Option (Signature F))
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out) :
    OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) (Out × Log F Msg) :=
  (fun r => (r.1, r.2.2)) <$> (simulateQ (fixedNativeSignerImpl tab) P).run (0, [])

private theorem paddedOpen_fixed (tab : Nat × Msg → Option (Signature F))
    (P : OracleComp (MixedSpec ScalarKey DeviceKey Device) A) (st : PassLog F Msg) :
    (simulateQ (fixedSignerImpl tab) (paddedOpen P)).run st = (fun a => (a, st)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [paddedOpen]
  | query_bind t next ih =>
    simp only [paddedOpen, simulateQ_bind, simulateQ_spec_query, paddedOpenImpl, fixedSignerImpl,
      StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind] at ih ⊢
    exact bind_congr ih

/-- The entire ordinal counter and log agree through the mixed translation, even from
an existing pass state. Thus even a refusal advances both interpreters on the same call. -/
theorem fixedSigner_translateSignedMixed (tab : Nat × Msg → Option (Signature F))
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out) (st : PassLog F Msg) :
    (simulateQ (fixedSignerImpl tab) (translateSignedMixed P)).run st =
      translateMixed ((simulateQ (fixedNativeSignerImpl tab) P).run st) := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => simp [translateSignedMixed, translateMixed]
  | query_bind t next ih =>
    simp only [translateSignedMixed, translateMixed, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    cases t with
    | inl t =>
      rw [show (simulateQ (fixedSignerImpl tab) (translateSignedMixedImpl (.inl t))).run st = _ from
        paddedOpen_fixed tab (translateMixedImpl t) st]
      simp only [fixedNativeSignerImpl, StateT.run_lift, simulateQ_bind, simulateQ_spec_query,
        simulateQ_pure, bind_assoc, pure_bind, bind_map_left]
      exact bind_congr fun a => ih a st
    | inr msg =>
      simp only [translateSignedMixedImpl, simulateQ_spec_query, fixedSignerImpl, fixedNativeSignerImpl,
        StateT.run, pure_bind]
      exact ih (tab (st.1, msg)) _

/-- Resolve fixed signing either before or after decoration, keeping the honest base log. -/
theorem fixedSignerProver_decorateSignedMixed {n : ℕ} (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (tab : Nat × Msg → Option (Signature F)) :
    fixedSignerProver tab (decorateSignedMixed key P) =
      (fun z => ((z.1.1, z.2), z.1.2)) <$>
        decorateMixed (fun i (o : Out × Log F Msg) => key i o.1) (fixedNativeSignerProver tab P) := by
  simp only [fixedSignerProver, decorateSignedMixed, decorateMixed, fixedNativeSignerProver, translateMixed,
    simulateQ_bind, simulateQ_pure, simulateQ_map, StateT.run_bind, StateT.run_pure, map_bind,
    map_pure, bind_map_left]
  rw [show (simulateQ (fixedSignerImpl tab) (translateSignedMixed P)).run (0, []) = _ from
    fixedSigner_translateSignedMixed tab P (0, [])]
  refine bind_congr fun v => ?_
  rw [paddedOpen_fixed, bind_map_left]

/-- With ordinary verifier lookups included, the public bound is `q + n + n`, hence `q + 8`
for the four-slot compact presentation, under every fixed signing table. -/
theorem proveVerify_decorateSignedMixed_bound {n : ℕ} {Stmt Proof Commit : Fin n → Type}
    (S : StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
      (Out × (Fin n → FieldWord × Device)))
    (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (tab : Nat × Msg → Option (Signature F)) (q : ℕ)
    (hP : IsQueryBoundP P (fun t => isSignedNativeMixedQuery t = true) q) :
    IsQueryBoundP (proveVerify (loggedSetting S) (fixedSignerProver tab (decorateSignedMixed key P)))
      (fun t => t.isRight = true) (q + n + n) :=
  proveVerify_isQueryBoundP _ _ (fixedSignerProver_bound tab _ (q + n) (decorateSignedMixed_queryBound key P q hP))


section Verify

variable {n : ℕ} {Stmt Proof Commit : Fin n → Type}
variable {H Chal Input Output : Type}

private def pullbackSetting (S : StarSetting n Stmt Proof Commit H Chal Output)
    (f : Input → Output) : StarSetting n Stmt Proof Commit H Chal Input where
  fs := S.fs
  stmt i o := S.stmt i (f o)
  proof i o := S.proof i (f o)
  hashIn := S.hashIn
  hashIn_inj := S.hashIn_inj
  ok o := S.ok (f o)

private theorem starVerifyRun_pullback [DecidableEq H] [DecidableEq Chal]
    (S : StarSetting n Stmt Proof Commit H Chal Output) (f : Input → Output)
    (P : OracleComp (ProverSpec H Chal) Input) :
    starVerifyRun S (f <$> P) = starVerifyRun (pullbackSetting S f) P := by
  have hP : proveVerify S (f <$> P) =
      (fun z => (f z.1, z.2)) <$> proveVerify (pullbackSetting S f) P := by
    simp only [proveVerify, liftProver, simulateQ_map, bind_map_left, map_bind, map_pure]
    rfl
  simp only [starVerifyRun, liveRun, hP, simulateQ_map, StateT.run_map, Functor.map_map]
  rfl

variable [DecidableEq ScalarKey] [DecidableEq DeviceKey] [SampleableType Device]
variable [DecidableEq (FieldWord × Device)]
variable [UniformAnswerMeasure ((Unit →ₒ FieldWord × Device) : OracleSpec Unit)]

/-- The native ideal verifier at one fixed signing table reads the original proof and log
and queries the native interfaces in verifier order. -/
noncomputable def fixedNativeSignedVerify (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (tab : Nat × Msg → Option (Signature F))
    (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool) : ProbComp Bool :=
  (fun z => nativeAccepts z.1.1.1 z.1.1.2 z.1.2) <$>
    (simulateQ nativeMixedImpl (scanNativeMixed (fun i (o : Out × Log F Msg) => key i o.1)
      (fixedNativeSignerProver tab P))).run (fun _ => none, fun _ => none)

/-- For every addressed signing table, the full adaptive native verification and the
actual wrapped compact verifier have the same acceptance law. The native acceptance
adapter sees the chronological original-run log from the same signing calls. -/
theorem starVerifyRun_decorateSignedMixed_native
    (S : StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
      (Out × (Fin n → FieldWord × Device)))
    (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (tab : Nat × Msg → Option (Signature F))
    (W : (Out × (Fin n → FieldWord × Device)) × Log F Msg → Prop)
    (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool)
    (hkey : ∀ i z, S.hashOf i z = key i z.1)
    (haccept : ∀ o a log, (restrictS (loggedSetting S) W).accepts ((o, a), log) a =
      nativeAccepts o log (fun i => mixedReply (key i o) (a i))) :
    starVerifyRun (restrictS (loggedSetting S) W) (fixedSignerProver tab (decorateSignedMixed key P)) =ᵈ
      fixedNativeSignedVerify key P tab nativeAccepts := by
  rw [fixedSignerProver_decorateSignedMixed, starVerifyRun_pullback]
  let regroup (z : (Out × Log F Msg) × (Fin n → FieldWord × Device)) := ((z.1.1, z.2), z.1.2)
  have he := starVerifyRun_decorated_native (pullbackSetting (restrictS (loggedSetting S) W) regroup)
    (fun i (o : Out × Log F Msg) => key i o.1) (fixedNativeSignerProver tab P)
    (fun o a => nativeAccepts o.1 o.2 a) (fun i z => hkey i (z.1.1, z.2))
    (fun o a => haccept o.1 a o.2)
  simpa only [fixedNativeSignedVerify, Functor.map_map] using he

end Verify
end DeviceBinding.Signing
