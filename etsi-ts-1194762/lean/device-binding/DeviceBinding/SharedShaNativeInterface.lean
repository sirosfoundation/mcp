-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaSchedule
import DeviceBinding.InnerDigestNativeVerify
import DeviceBinding.ChallengeBound

/-! # Public recomputation at the independent native authentication interface -/

namespace DeviceBinding.SharedShaXmd

open OracleComp OracleSpec ENNReal Socket

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000

private def p7Raw {limbs reps : Nat} (bytes : ByteArray) :
    OracleComp (InnerDigestNative.Source limbs reps) BindingDigest :=
  InnerDigestNative.query (t := .inl (.inl (.inl (.inr bytes))))

/-- Query the native scalar port and recompute that value through its three
public raw SHA byte addresses. -/
def p7Probe (limbs reps : Nat) (msg dst : ByteArray) :
    OracleComp (InnerDigestNative.Source limbs reps) Bool := do
  let supplied ← InnerDigestNative.query (t := .inr (.inl (dst, msg)))
  let b0 ← p7Raw (b0Key msg dst)
  let b1 ← p7Raw (blockKey b0.val 1 dst)
  let b2 ← p7Raw (blockKey (b0.val ^^^ b1.val) 2 dst)
  pure (supplied == bbsScalarView (toFieldWord (output b1 b2)))

/-- The witness only uses one scalar request, three inner reads and no binding
requests. Its scalar request is independent of both native bridge budgets. -/
theorem p7Probe_budget (limbs reps : Nat) (msg dst : ByteArray) (inner : Bool) :
    IsQueryBoundP (p7Probe limbs reps msg dst)
      (fun t => InnerDigestNative.bridgeCost inner t = true) (if inner then 3 else 0) := by
  let counted := fun t : (InnerDigestNative.Source limbs reps).Domain =>
    InnerDigestNative.bridgeCost inner t = true
  have hscalar : IsQueryBoundP (InnerDigestNative.query (limbs := limbs) (reps := reps)
      (t := .inr (.inl (dst, msg)))) counted 0 :=
    (isQueryBoundP_query_iff _ _ 0).2 (by change false = true → 0 < 0; simp)
  have hraw (bytes : ByteArray) : IsQueryBoundP (p7Raw (limbs := limbs) (reps := reps) bytes)
      counted (if inner then 1 else 0) :=
    (isQueryBoundP_query_iff _ _ _).2 (by
      cases inner
      · change false = true → 0 < 0; simp
      · change true = true → 0 < 1; simp)
  have ha : (if inner then 3 else 0) =
      0 + ((if inner then 1 else 0) + ((if inner then 1 else 0) + ((if inner then 1 else 0) + 0))) := by
    cases inner <;> decide
  rw [ha]
  refine isQueryBoundP_bind hscalar (fun _ _ => ?_)
  refine isQueryBoundP_bind (hraw _) (fun _ _ => ?_)
  refine isQueryBoundP_bind (hraw _) (fun _ _ => ?_)
  exact isQueryBoundP_bind (hraw _) (fun _ _ => isQueryBoundP_pure _ _ 0)

/-- The same query sequence, with the scalar role interpreted by its public
XMD handler and all digest reads served by the same raw table. -/
def sharedScalarProbe (msg dst : ByteArray) : OracleComp Raw Bool := do
  let supplied ← evalPublicAddress (.hashToScalar dst msg)
  let rawWord ← nativeExpand msg dst
  pure (supplied == .inl (bbsScalarView rawWord))

theorem sharedScalarProbe_registered (slot : Fin 3) (msg : ByteArray) :
    sharedScalarProbe msg (mixedScalarDST slot) = (do
      let supplied ← evalPublicAddress (mixedAddress slot.castSucc msg)
      let rawWord ← nativeExpand msg (mixedScalarDST slot)
      pure (supplied == .inl (bbsScalarView rawWord))) := by
  rw [mixedAddress_scalar]
  rfl

/-- An arbitrary prior cache is allowed, including cached block addresses or
a previous evaluation of exactly the same registered scalar input. -/
theorem sharedScalarProbe_certain (msg dst : ByteArray) (initial : Cache) :
    Pr{let b ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (sharedScalarProbe msg dst) initial}[b = true] = 1 := by
  obtain ⟨keys, hkeys⟩ := Signing.Table.finiteKeys (sharedScalarProbe msg dst)
  have he := Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) (sharedScalarProbe msg dst) keys 0 initial hkeys
  have hf (sha : ByteArray → BindingDigest) :
      simulateQ (Signing.Table.fixed sha) (sharedScalarProbe msg dst) = pure true := by
    simp only [sharedScalarProbe, evalPublicAddress, simulateQ_bind, simulateQ_map, nativeExpand_fixed,
      map_pure, pure_bind, simulateQ_pure, Function.comp_apply, beq_self_eq_true]
  rw [← he.prEvent_eq (· = true)]
  simp only [hf]
  exact (EvalDistEq.bind_const _ _).prEvent_eq (· = true) |>.trans (by simp)

private theorem independentScalar_fibre (centre : FieldWord) :
    Pr{let w ← $ᵗ FieldWord}[bbsScalarView w = bbsScalarView centre] ≤
      (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount := by
  rw [SampleableType.prEvent_uniformSample]
  have h : ((Finset.univ.filter fun w : FieldWord => bbsScalarView w = bbsScalarView centre).card : ℝ≥0∞)
      ≤ (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) := by
    exact_mod_cast wordModulo_fibre_le bbsScalarOrder centre
  have hc : Fintype.card FieldWord = fieldWordCount := Fintype.card_fin _
  rw [hc]
  exact ENNReal.div_le_div_right h _

private def independentScalarProbe (msg dst : ByteArray) : ProbComp Bool := do
  let supplied ← $ᵗ FieldWord
  let rawWord ← Signing.Table.run (fun _ => $ᵗ BindingDigest) (nativeExpand msg dst) (fun _ => none)
  pure (bbsScalarView supplied == bbsScalarView rawWord)

private theorem independentScalarProbe_bound (msg dst : ByteArray) :
    Pr{let b ← independentScalarProbe msg dst}[b = true] ≤
      (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount := by
  unfold independentScalarProbe
  rw [EvalDistEq.prEvent_eq (EvalDistEq.bind_bind_swap _ _ _) (· = true)]
  apply prEvent_bind_le_of_forall_le
  intro centre
  have hmap : (fun w : FieldWord => bbsScalarView w == bbsScalarView centre) <$> ($ᵗ FieldWord) =
      ($ᵗ FieldWord >>= fun w => pure (bbsScalarView w == bbsScalarView centre)) :=
    map_eq_bind_pure_comp _ _ _
  rw [← hmap, prEvent_map]
  simpa only [beq_iff_eq] using independentScalar_fibre centre

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

private noncomputable def runIndependentClient {limbs reps : Nat} {Out : Type}
    (secret : P256Scalar) (client : OracleComp (InnerDigestNative.Source limbs reps) Out) : ProbComp Out :=
  (fun z => z.1.1.1) <$> (simulateQ Socket.twoImpl (InnerDigestSigning.withSigner
    (fun digest => Signing.randomizedSign p256XModOrder p256Generator secret
      (InnerDigestSigning.p256Representative digest))
    (DerivedAuxiliary.inline InnerDigestNative.auxImpl client (fun _ => none, fun _ => none))
    (0, []))).run (fun _ => none, fun _ => none)

/-- Run the probe through the same independent handlers as the native verifier. -/
private noncomputable def runIndependentProbe (secret : P256Scalar) (limbs reps : Nat)
    (msg dst : ByteArray) : ProbComp Bool := runIndependentClient secret (p7Probe limbs reps msg dst)

private theorem signer_coins {limbs reps : Nat} {A : Type}
    (draw : BindingDigest → ProbComp (Option (Signing.Signature P256Scalar))) (coins : ProbComp A)
    (log : Signing.PassLog P256Scalar ByteArray) :
    (simulateQ (InnerDigestSigning.impl draw)
      (liftComp coins (InnerDigestNative.SignedSpec limbs reps))).run log =
      (fun a => (a, log)) <$> liftComp coins (InnerSpec ByteArray (BindingTail limbs reps)) := by
  induction coins using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind n next ih =>
      rw [liftComp_bind, liftComp_bind, simulateQ_bind, StateT.run_bind, map_bind]
      rw [liftComp_liftM_query, liftComp_liftM_query]
      change (simulateQ (InnerDigestSigning.impl draw)
        (liftM ((InnerDigestNative.SignedSpec limbs reps).query (.inl (.inl (.inl n)))))).run log >>= _ = _
      rw [simulateQ_spec_query, InnerDigestSigning.impl, StateT.run_lift]
      simp only [bind_assoc, pure_bind]
      exact bind_congr ih

private theorem two_coins {limbs reps : Nat} {A : Type} (coins : ProbComp A)
    (st : Socket.Cache ByteArray BindingDigest × Socket.Cache (BindingDigest × BindingTail limbs reps) BindingDigest) :
    (simulateQ Socket.twoImpl (liftComp coins (InnerSpec ByteArray (BindingTail limbs reps)))).run st =
      (fun a => (a, st)) <$> coins := by
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t σ
  rw [OracleComp.liftComp_query]
  change (simulateQ Socket.twoImpl
    (liftM ((InnerSpec ByteArray (BindingTail limbs reps)).query (.inl (.inl t))) :
      OracleComp (InnerSpec ByteArray (BindingTail limbs reps)) (unifSpec.Range t))).run σ = _
  rw [simulateQ_spec_query]
  simp [Socket.twoImpl, StateT.run_lift]

private theorem innerRaw_eq {limbs reps : Nat} (bytes : ByteArray)
    (st : Socket.Cache ByteArray BindingDigest × Socket.Cache (BindingDigest × BindingTail limbs reps) BindingDigest) :
    (Socket.twoImpl (.inl (.inr bytes))).run st =
      (fun z => (z.1, z.2, st.2)) <$>
        (Signing.Table.impl (fun _ => $ᵗ BindingDigest) (.inr bytes)).run st.1 := by
  change ((roStep bytes).run st.1 >>= fun z => pure (z.1, z.2, st.2)) = _
  trans (fun z => (z.1, z.2, st.2)) <$> (roStep bytes).run st.1
  · exact (map_eq_bind_pure_comp _ _ _).symm
  congr 1
  cases h : st.1 bytes with
  | none =>
    rw [roStep_run_fresh _ _ h]
    simp only [Signing.Table.impl, StateT.run, h]
    rfl
  | some d =>
    rw [Socket.Derived.roStep_run_cached _ _ h]
    simp only [Signing.Table.impl, StateT.run, h]

private theorem runInlineScalar {limbs reps : Nat} (key : InnerDigestNative.ScalarKey)
    (s : InnerDigestNative.AuxState limbs reps) :
    StateT.run (fun st => liftComp ((InnerDigestNative.auxImpl (.inl key)).run st)
        (InnerDigestNative.SignedSpec limbs reps)) s =
      liftComp ((InnerDigestNative.auxImpl (.inl key)).run s) (InnerDigestNative.SignedSpec limbs reps) := rfl

private theorem runIndependentProbe_eq (secret : P256Scalar) (limbs reps : Nat) (msg dst : ByteArray) :
    runIndependentProbe secret limbs reps msg dst = independentScalarProbe msg dst := by
  simp only [runIndependentProbe, runIndependentClient, independentScalarProbe, p7Probe, p7Raw, InnerDigestNative.query,
    InnerDigestSigning.withSigner, DerivedAuxiliary.inline, simulateQ_bind, StateT.run_bind,
    simulateQ_spec_query, DerivedAuxiliary.inlineImpl, InnerDigestSigning.impl, StateT.run_lift,
    simulateQ_pure, StateT.run_pure, @innerRaw_eq limbs reps, @runInlineScalar limbs reps,
    @signer_coins limbs reps, simulateQ_map, StateT.run_map, @two_coins limbs reps]
  have hf := roStep_run_fresh (dst, msg)
    (fun _ : InnerDigestNative.ScalarKey => (none : Option FieldWord)) rfl
  change roStep (dst, msg) (fun _ => none) = _ at hf
  simp only [Signing.Table.run, nativeExpand, expand, raw, simulateQ_map, simulateQ_bind, simulateQ_spec_query,
    simulateQ_pure, StateT.run_map, StateT.run_bind, StateT.run_pure]
  simp only [InnerDigestNative.auxImpl, StateT.run, hf, map_eq_bind_pure_comp, Function.comp_apply,
    bind_assoc, pure_bind]
  rfl

private theorem runIndependentProbe_bound (secret : P256Scalar) (limbs reps : Nat) (msg dst : ByteArray) :
    Pr{let b ← runIndependentProbe secret limbs reps msg dst}[b = true] ≤
      (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount := by
  rw [runIndependentProbe_eq]
  exact independentScalarProbe_bound msg dst

private theorem withVerifier_output {limbs reps : Nat} {Out : Type}
    (client : OracleComp (InnerDigestNative.Source limbs reps) Out)
    (scalarKey : Fin 3 → Out → InnerDigestNative.ScalarKey) (message : Out → ByteArray)
    (tail : Out → BindingTail limbs reps) :
    (fun o => o.output) <$> InnerDigestNative.withVerifier client scalarKey message tail =
      (client >>= fun o => (fun _ => o) <$>
        InnerDigestNative.withVerifier (pure o) scalarKey message tail) := by
  simp only [InnerDigestNative.withVerifier, map_bind, map_pure, pure_bind]

private theorem runIndependentClient_map {limbs reps : Nat} {Out B : Type} (secret : P256Scalar)
    (f : Out → B) (client : OracleComp (InnerDigestNative.Source limbs reps) Out) :
    runIndependentClient secret (f <$> client) = f <$> runIndependentClient secret client := by
  simp only [runIndependentClient, DerivedAuxiliary.inline, InnerDigestSigning.withSigner, simulateQ_map,
    StateT.run_map, Functor.map_map]

private theorem runIndependentClient_preserves {limbs reps : Nat} {Out B : Type} (secret : P256Scalar)
    (client : OracleComp (InnerDigestNative.Source limbs reps) Out)
    (suffix : Out → OracleComp (InnerDigestNative.Source limbs reps) B) :
    runIndependentClient secret (client >>= fun a => (fun _ => a) <$> suffix a) =ᵈ
      runIndependentClient secret client := by
  simp only [runIndependentClient, DerivedAuxiliary.inline, InnerDigestSigning.withSigner, simulateQ_bind,
    StateT.run_bind, simulateQ_map, StateT.run_map, map_bind, Functor.map_map]
  conv_rhs => rw [map_eq_bind_pure_comp]
  apply EvalDistEq.bind_congr (by rfl)
  intro a
  exact EvalDistEq.map_const _ _

/-- The scored native run retains the probe's Boolean output after its real
verifier reads, with no restriction on the tail, message or scan callbacks. -/
theorem original_probe_bound (secret : P256Scalar) (limbs reps : Nat) (msg dst : ByteArray)
    (scalarKey : Fin 3 → Bool → InnerDigestNative.ScalarKey) (message : Bool → ByteArray)
    (tail : Bool → BindingTail limbs reps) :
    Pr{let z ← InnerDigestNative.original secret (p7Probe limbs reps msg dst) scalarKey message tail}[z.1.1.output = true] ≤ (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount := by
  let client := p7Probe limbs reps msg dst
  have he : ((fun z => z.1.1.output) <$> InnerDigestNative.original secret client scalarKey message tail) =
      runIndependentClient secret ((fun o => o.output) <$>
        InnerDigestNative.withVerifier client scalarKey message tail) := by
    rw [runIndependentClient_map]
    simp only [runIndependentClient, InnerDigestNative.original, InnerDigestNative.signedProgram, Functor.map_map]
  have hd : runIndependentClient secret ((fun o => o.output) <$>
      InnerDigestNative.withVerifier client scalarKey message tail) =ᵈ runIndependentProbe secret limbs reps msg dst := by
    rw [withVerifier_output]
    exact runIndependentClient_preserves secret client _
  have hmap := prEvent_map (InnerDigestNative.original secret client scalarKey message tail)
    (fun z => z.1.1.output) (fun b : Bool => b = true)
  change Pr{let z ← InnerDigestNative.original secret client scalarKey message tail}[z.1.1.output = true] ≤ _
  rw [← hmap, he, hd.prEvent_eq (· = true)]
  exact runIndependentProbe_bound secret limbs reps msg dst

/-- A fixed registered scalar input is a witness against replacing the public
shared table by the independent P7 scalar and raw digest ports. The event is
the client output, which the native verifier retains. -/
theorem registeredP7_recomputation_gap (secret : P256Scalar) (limbs reps : Nat) (slot : Fin 3)
    (msg : ByteArray) (scalarKey : Fin 3 → Bool → InnerDigestNative.ScalarKey)
    (message : Bool → ByteArray) (tail : Bool → BindingTail limbs reps) :
    1 - (wordModulusFibreCeiling bbsScalarOrder : ℝ≥0∞) / fieldWordCount ≤
      Pr{let b ← (Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (sharedScalarProbe msg (mixedScalarDST slot)) (fun _ => none))}[b = true] -
      Pr{let z ← (InnerDigestNative.original secret
        (p7Probe limbs reps msg (mixedScalarDST slot)) scalarKey message tail)}[z.1.1.output = true] := by
  rw [sharedScalarProbe_certain]
  exact tsub_le_tsub_left (original_probe_bound secret limbs reps msg _ scalarKey message tail) _

end DeviceBinding.SharedShaXmd
