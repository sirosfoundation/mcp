-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SigningMixed

/-! # The native mixed verifier against one randomized signer -/

namespace DeviceBinding.Signing

open OracleComp OracleSpec Star Socket

set_option exponentiation.threshold 1024

variable {ScalarKey DeviceKey Device F Msg Out : Type}
variable [DecidableEq ScalarKey] [DecidableEq DeviceKey] [SampleableType Device]

private abbrev NativeSignedState (ScalarKey DeviceKey Device F Msg : Type) :=
  NativeMixedCache ScalarKey DeviceKey Device × PassLog F Msg

private noncomputable def nativeSignedImpl : QueryImpl (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg)
    (StateT (NativeSignedState ScalarKey DeviceKey Device F Msg) (OracleComp (Table.ReplySpec F Msg)))
  | .inl t => fun st => (fun r => (r.1, r.2, st.2)) <$>
      simulateQ coinsOpen ((nativeMixedImpl t).run st.1)
  | .inr msg => fun st => (fun v => (v, st.1, advanceLog st.2 msg v)) <$>
      (Table.ReplySpec F Msg).query (.inr (st.2.1, msg))

private theorem nativeSignedImpl_fixed
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (tab : Nat × Msg → Option (Signature F)) (cache : NativeMixedCache ScalarKey DeviceKey Device)
    (log : PassLog F Msg) :
    simulateQ (Table.fixed tab) ((simulateQ nativeSignedImpl P).run (cache, log)) =
      (fun z => (z.1.1, z.2, z.1.2)) <$>
        (simulateQ nativeMixedImpl ((simulateQ (fixedNativeSignerImpl tab) P).run log)).run cache := by
  induction P using OracleComp.inductionOn generalizing cache log with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at ih ⊢
    cases t with
    | inl t =>
      simp only [nativeSignedImpl, StateT.run, simulateQ_map, fixed_coins, bind_map_left]
      have hLift : StateT.lift (m := OracleComp (NativeMixedSpec ScalarKey DeviceKey Device))
          ((NativeMixedSpec ScalarKey DeviceKey Device).query t) log =
          (((NativeMixedSpec ScalarKey DeviceKey Device).query t : OracleComp (NativeMixedSpec ScalarKey DeviceKey Device) _) >>= fun v => pure (v, log)) := rfl
      simp only [fixedNativeSignerImpl, hLift, simulateQ_bind, simulateQ_spec_query, simulateQ_pure, map_bind]
      change _ = (nativeMixedImpl t >>= fun x => pure (x, log)).run cache >>= _
      rw [StateT.run_bind, bind_assoc]
      simp only [StateT.run_pure, pure_bind]
      exact bind_congr fun v => ih v.1 v.2 log
    | inr msg =>
      simp only [nativeSignedImpl, fixedNativeSignerImpl, StateT.run, simulateQ_map, simulateQ_spec_query,
        Table.fixed, map_pure, pure_bind]
      exact ih (tab (log.1, msg)) cache (advanceLog log msg (tab (log.1, msg)))

variable {n : ℕ} {Stmt Proof Commit : Fin n → Type}

/-- The native prover runs against the original scalar and device interfaces and a live,
addressed signing port. The verifier then rereads the native keys and tests the original log. -/
noncomputable def nativeSignedVerify (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool) :
    OracleComp (Table.ReplySpec F Msg) Bool := do
  let (o, cache, log) ← (simulateQ nativeSignedImpl P).run ((fun _ => none, fun _ => none), (0, []))
  let replies ← simulateQ coinsOpen ((simulateQ nativeMixedImpl (seqFin fun i => askNativeMixed (key i o))).run cache)
  pure (nativeAccepts o log.2 replies.1)

/-- Freezing the signing cells of this native verifier gives the ordinary native adaptive game
with the native random-oracle caches and recorded original log. -/
theorem nativeSignedVerify_fixed (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
    (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
    (tab : Nat × Msg → Option (Signature F))
    (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool) :
    simulateQ (Table.fixed tab) (nativeSignedVerify key P nativeAccepts) =
      fixedNativeSignedVerify key P tab nativeAccepts := by
  rw [nativeSignedVerify, simulateQ_bind, nativeSignedImpl_fixed, bind_map_left, fixedNativeSignedVerify]
  simp only [scanNativeMixed, fixedNativeSignerProver, bind_map_left, simulateQ_bind, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, map_bind, map_pure]
  exact bind_congr fun z => by rw [fixed_coins]

variable [DecidableEq (FieldWord × Device)] [Fintype Device] [Inhabited (FieldWord × Device)]
variable (S : StarSetting n Stmt Proof Commit (ScalarKey ⊕ DeviceKey) (FieldWord × Device)
  (Out × (Fin n → FieldWord × Device)))
variable (key : Fin n → Out → ScalarKey ⊕ DeviceKey)
variable (P : OracleComp (NativeMixedWithSigner ScalarKey DeviceKey Device F Msg) Out)
variable (W : (Out × (Fin n → FieldWord × Device)) × Log F Msg → Prop)
variable (nativeAccepts : Out → Log F Msg → (Fin n → Nat ⊕ Device) → Bool)

/-- For each fixed table, the native signed verification event equals the actual
positional verification event used by the signing-aware extractor. -/
theorem nativeSignedVerify_fixed_prEvent (q : ℕ)
    (hq : IsQueryBoundP P (fun t => isSignedNativeMixedQuery t = true) q)
    (hkey : ∀ i z, S.hashOf i z = key i z.1)
    (haccept : ∀ o a log, (restrictS (loggedSetting S) W).accepts ((o, a), log) a =
      nativeAccepts o log (fun i => mixedReply (key i o) (a i)))
    (tab : Nat × Msg → Option (Signature F)) :
    Pr{let b ← simulateQ (Table.fixed tab) (nativeSignedVerify key P nativeAccepts)}[b = true] =
      Pr{let b ← simulateQ (Table.fixed tab) (signingVerify S (decorateSignedMixed key P) (q + n) W)}[b = true] := by
  let : UniformAnswerMeasure ((Unit →ₒ FieldWord × Device) : OracleSpec Unit) :=
    UniformAnswerMeasure.ofFiniteNonempty _
  let P' := decorateSignedMixed key P
  let L := restrictS (loggedSetting S) W
  let p := fixedSignerProver tab P'
  have hBound := fixedSignerProver_bound tab P' (q + n) (decorateSignedMixed_queryBound key P q hq)
  rw [nativeSignedVerify_fixed, ← (starVerifyRun_decorateSignedMixed_native S key P tab W nativeAccepts hkey haccept).prEvent_eq]
  calc
    Pr{let b ← starVerifyRun L p}[b = true] =
        Pr{let cr ← (do let c ← $ᵗ (Fin (q + n + n) → FieldWord × Device)
                        let r ← posRun L p (q + n) c
                        pure (c, r))}[accRun L cr.1 cr.2 = true] :=
      (posRunFaithful L p (q + n)
        ((isQueryBoundP_congr_pred fun t => by cases t <;> simp).mpr hBound)).symm
    _ = _ := by
      simp only [signingVerify, simulateQ_bind, fixed_coins, simulateQ_map, signedPosRun_fixed, prEvent_norm]
      rfl

variable {Point : Type} [DecidableEq Msg] [Field F] [Fintype F] [AddCommGroup Point] [Module F Point]

/-- The verifier accepting through the live native interfaces has the same winning
probability as the signing-aware positional verifier. Both use a single physical
randomized signer, with its original-run log included in the decision. -/
theorem nativeSignedVerify_live_prEvent (xModOrder : Point → F) (G : Point) (hash : Msg → F) (d : F)
    (q : ℕ) (hq : IsQueryBoundP P (fun t => isSignedNativeMixedQuery t = true) q)
    (hkey : ∀ i z, S.hashOf i z = key i z.1)
    (haccept : ∀ o a log, (restrictS (loggedSetting S) W).accepts ((o, a), log) a =
      nativeAccepts o log (fun i => mixedReply (key i o) (a i))) :
    Pr{let b ← deviceRun xModOrder G hash d (nativeSignedVerify key P nativeAccepts)}[b = true] =
      Pr{let b ← deviceRun xModOrder G hash d (signingVerify S (decorateSignedMixed key P) (q + n) W)}[b = true] := by
  let native := nativeSignedVerify key P nativeAccepts
  let padded := signingVerify S (decorateSignedMixed key P) (q + n) W
  obtain ⟨kn, hn⟩ := Table.finiteKeys native
  obtain ⟨kp, hp⟩ := Table.finiteKeys padded
  let keys := kn ++ kp
  have hn' : IsQueryBoundP native (fun t => Table.outside keys t = true) 0 :=
    IsQueryBoundP.of_imp (fun t => by cases t <;> simp [keys, Table.outside]; tauto) hn
  have hp' : IsQueryBoundP padded (fun t => Table.outside keys t = true) 0 :=
    IsQueryBoundP.of_imp (fun t => by cases t <;> simp [keys, Table.outside]) hp
  have fixed (pc : OracleComp (Table.ReplySpec F Msg) Bool)
      (h : IsQueryBoundP pc (fun t => Table.outside keys t = true) 0) :
      (Table.prefill (Table.drawAt xModOrder G hash d) keys (fun _ => none) >>= fun c =>
        simulateQ (Table.fixed (fun k => (c k).getD none)) pc) =ᵈ deviceRun xModOrder G hash d pc := by
    rw [deviceRun, Table.live_output]
    exact Table.fixedTable _ _ _ none h
  change Pr{let b ← deviceRun xModOrder G hash d native}[b = true] =
    Pr{let b ← deviceRun xModOrder G hash d padded}[b = true]
  rw [← (fixed native hn').prEvent_eq, ← (fixed padded hp').prEvent_eq]
  exact prEvent_bind_congr _ _ _ _ _ fun c =>
    nativeSignedVerify_fixed_prEvent S key P W nativeAccepts q hq hkey haccept (fun k => (c k).getD none)

end DeviceBinding.Signing
