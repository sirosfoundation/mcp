-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousRegisteredAccountabilityResidual
import DeviceBinding.AnonymousRegisteredNativeCollision
import DeviceBinding.AnonymousSearchPickedScan

/-! # The completed honest-fresh residual of the registered evidence run

A returned explanation that names an honest enrollment whose exact message
is fresh in that enrollment's original signing log splits on the same run.
Either the returned signature is still fresh up to sign in the attributed
key's full physical log, which makes the public scan succeed in the ordinary
multi-user challenge, or a signature produced after the original pass by the
same key on the same physical message reconstructs the original point K up
to sign. The second event is charged on the actual replay suffix.
-/

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon Rewinding
open Signing.ReplayAuxiliary (baseCost embed)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {honest : Nat} {A B : Type}

/-! ## Reachability through simulations -/

theorem reached_of_simulateQ {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (OracleComp spec')) (P : OracleComp spec A) {z : A}
    (seen : z ∈ support (simulateQ impl P)) : z ∈ support P := by
  induction P using OracleComp.inductionOn with
  | pure _ =>
    simp only [simulateQ_pure, support_pure, Set.mem_singleton_iff] at seen ⊢
    exact seen
  | query_bind q cont ih =>
    rw [simulateQ_bind, mem_support_bind_iff] at seen
    obtain ⟨answer, _, reached⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨answer, by simp, ih answer reached⟩

theorem reached_of_simulateQ_run {ι ι' σ : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'}
    (impl : QueryImpl spec (StateT σ (OracleComp spec'))) (P : OracleComp spec A) (s : σ) {z : A × σ}
    (seen : z ∈ support ((simulateQ impl P).run s)) : z.1 ∈ support P := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure a =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at seen
    simp [seen]
  | query_bind q cont ih =>
    rw [simulateQ_bind, StateT.run_bind, mem_support_bind_iff] at seen
    obtain ⟨step, _, reached⟩ := seen
    rw [mem_support_bind_iff]
    exact ⟨step.1, by simp, ih step.1 step.2 reached⟩

theorem fixedRun_reached (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (logs : Logs honest) {z : A × Logs honest}
    (seen : z ∈ support (fixedRun sha keys P logs)) : z ∈ support (run keys P logs) :=
  reached_of_simulateQ _ _ seen

/-! ## Physical logs at the open public SHA port -/

private theorem step_run' (keys : Fin honest → EnrollmentSecret) (q : (Ports honest).Domain) (logs : Logs honest) :
    (step keys q).run logs = (fun r => (r, updated logs q r)) <$> answer keys q := rfl

private theorem record_append' (before after : Logs honest) (who : Fin honest)
    (msg : ByteArray) (reply : Option (Signing.Signature P256Scalar)) :
    (before.append after).record who msg reply = before.append (after.record who msg reply) := by
  funext i
  by_cases h : i = who
  · subst i
    cases reply <;> simp [Logs.record, Logs.append, Signing.advanceLog, List.append_assoc]
  · simp [Logs.record, Logs.append, Function.update_of_ne h]

private theorem updated_append (before after : Logs honest) (q : (Ports honest).Domain)
    (r : (Ports honest).Range q) :
    updated (before.append after) q r = before.append (updated after q r) := by
  rcases q with (n | ⟨who,msg⟩) | msg
  · rfl
  · exact record_append' before after who msg r
  · rfl

/-- At the open SHA port, the native challenger's per-key logs from any
snapshot are that snapshot followed by the logs of a run from the given suffix. -/
theorem run_fromSnapshot (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A)
    (before after : Logs honest) :
    run keys P (before.append after) = (fun z => (z.1, before.append z.2)) <$> run keys P after := by
  induction P using OracleComp.inductionOn generalizing after with
  | pure a => simp [run]
  | query_bind q cont ih =>
    simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    rw [step_run', step_run']
    simp only [bind_map_left, updated_append]
    exact bind_congr fun r => ih r (updated after q r)

/-- A native program with no signing request leaves every per-key log unchanged. -/
theorem run_noSigning (keys : Fin honest → EnrollmentSecret) (P : OracleComp (Ports honest) A)
    (logs : Logs honest) (silent : IsQueryBoundP P (fun q => nativeSignCost q = true) 0) :
    run keys P logs = (fun z => (z.1, logs)) <$> run keys P logs := by
  induction P using OracleComp.inductionOn generalizing logs with
  | pure a => simp [run]
  | query_bind q cont ih =>
    rw [isQueryBoundP_query_bind_iff] at silent
    simp only [run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind] at ih ⊢
    rw [step_run']
    simp only [bind_map_left]
    rcases q with (n | ⟨who,msg⟩) | msg
    · exact bind_congr fun r => ih r logs (by simpa only [Nat.zero_sub, ite_self] using silent.2 r)
    · exact absurd silent.1 (by simp [nativeSignCost, baseCost])
    · exact bind_congr fun r => ih r logs (by simpa only [Nat.zero_sub, ite_self] using silent.2 r)

/-- Private coins pass through the native challenger without touching any log. -/
theorem run_liftComp (keys : Fin honest → EnrollmentSecret) (P : ProbComp A) (logs : Logs honest) :
    run keys (liftComp P (Ports honest)) logs = (fun a => (a, logs)) <$> liftComp P Raw := by
  induction P using OracleComp.inductionOn with
  | pure _ => simp [run]
  | query_bind q cont ih =>
    rw [liftComp_bind, run_bind, liftComp_query, liftComp_bind, liftComp_query]
    change (run keys ((Ports honest).query (.inl (.inl q))) logs >>= _) =
      (fun a => (a, logs)) <$> ((Raw.query (.inl q) : OracleComp Raw _) >>= _)
    have hq : run keys ((Ports honest).query (.inl (.inl q))) logs =
        (fun r => (r, logs)) <$> (Raw.query (.inl q) : OracleComp Raw _) := by
      simp only [run, simulateQ_spec_query]
      rfl
    rw [hq]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply] at ih ⊢
    exact bind_congr ih


theorem compiled_bind' (P : OracleComp (Requests honest) A) (N : A → OracleComp (Requests honest) B)
    (c : Cache honest) : compiled (P >>= N) c = (compiled P c >>= fun z => compiled (N z.1) z.2) := by
  simp only [compiled, simulateQ_bind, StateT.run_bind]

theorem compiled_map' (f : A → B) (P : OracleComp (Requests honest) A) (c : Cache honest) :
    compiled (f <$> P) c = (fun z => (f z.1, z.2)) <$> compiled P c := by
  simp only [compiled, simulateQ_map, StateT.run_map]

theorem run_map' (keys : Fin honest → EnrollmentSecret) (f : A → B) (P : OracleComp (Ports honest) A)
    (logs : Logs honest) : run keys (f <$> P) logs = (fun z => (f z.1, z.2)) <$> run keys P logs := by
  simp only [run, simulateQ_map, StateT.run_map]

/-! ## The original pass forwards every signing request -/

private theorem translated_record' (label : ByteArray → ByteArray) (prior virtual : Logs honest)
    (who : Fin honest) (msg : ByteArray) (r : Option (Signing.Signature P256Scalar)) :
    (translatedLogs label prior virtual).record who (label msg) r =
      translatedLogs label prior (virtual.record who msg r) := by
  funext i
  by_cases same : i = who
  · subst i
    cases r <;> simp [translatedLogs, Logs.record, Signing.advanceLog, List.append_assoc]
  · simp [translatedLogs, Logs.record, Function.update_of_ne same]

private theorem nextUnused' (c : Cache honest) (req : Request honest) (digest : BindingDigest)
    (r : Reply) (unused : Unused c req.ordinal) :
    Unused (Function.update c (req.key digest) (some r)) (req.ordinal+1) := by
  intro k future
  have ne : k ≠ req.key digest := by
    intro same
    have eq := congrArg Prod.fst same
    change k.1 = req.ordinal at eq
    omega
  rw [Function.update_of_ne ne]
  exact unused k (by omega)

/-- During a pass started from an empty forwarding cache, no cached request has the
current or a later ordinal, and the physical logs are the routed image of the
pass's own successful log, key by key. -/
def PassSynced (route : ByteArray → ByteArray) (st : Signing.PassLog P256Scalar (SignRequest honest))
    (c : Cache honest) (logs : Logs honest) : Prop :=
  Unused c st.1 ∧ logs = translatedLogs route (fun _ => []) (byDevice st.2)

private theorem nativeQuery (keys : Fin honest → EnrollmentSecret) (q : (Ports honest).Domain) (logs : Logs honest) :
    run keys ((Ports honest).query q) logs = (fun r => (r, updated logs q r)) <$> answer keys q := by
  simp only [run, simulateQ_spec_query]
  rfl

private theorem addressStep_synced (route : ByteArray → ByteArray) (keys : Fin honest → EnrollmentSecret)
    (q : (Ports honest).Domain) (st : Signing.PassLog P256Scalar (SignRequest honest)) (c : Cache honest)
    (logs : Logs honest) (sync : PassSynced route st c logs)
    {y : (((Ports honest).Range q × Signing.PassLog P256Scalar (SignRequest honest)) × Cache honest) × Logs honest}
    (seen : y ∈ support (run keys (compiled ((addressStep route q).run st) c) logs)) :
    PassSynced route y.1.1.2 y.1.2 y.2 := by
  rcases q with (n | ⟨who,msg⟩) | m
  · have step : (addressStep route (.inl (.inl n))).run st =
        (fun r => (r,st)) <$> ((Requests honest).query (.inl (.inl n)) : OracleComp (Requests honest) _) := by
      simp [addressStep, StateT.run_lift]
    have fwd : compiled (((Requests honest).query (.inl (.inl n))) : OracleComp (Requests honest) _) c =
        (fun r => (r,c)) <$> ((Ports honest).query (.inl (.inl n)) : OracleComp (Ports honest) _) := by
      simp [compiled, forward, StateT.run_lift]
    rw [step, compiled_map', fwd, Functor.map_map, run_map', nativeQuery, Functor.map_map, support_map] at seen
    obtain ⟨r, _, rfl⟩ := seen
    exact sync
  · let req : Request honest := ⟨st.1,who,msg,route msg⟩
    have step : (addressStep route (.inl (.inr (who,msg)))).run st =
        (fun r => (r,Signing.advanceLog st (who,msg) r)) <$>
          ((Requests honest).query (.inl (.inr req)) : OracleComp (Requests honest) _) := rfl
    have hnone : ∀ d, c (req.key d) = none := fun d => sync.1 _ le_rfl
    have fwd : compiled (((Requests honest).query (.inl (.inr req))) : OracleComp (Requests honest) _) c =
        ((Ports honest).query (.inr req.physical) : OracleComp (Ports honest) _) >>= fun d =>
          (fun r => (r, Function.update c (req.key d) (some r))) <$>
            ((Ports honest).query (.inl (.inr (req.who,req.physical))) : OracleComp (Ports honest) _) := by
      simp only [compiled, simulateQ_spec_query, forward, StateT.run, hnone, map_eq_bind_pure_comp]
      rfl
    rw [step, compiled_map', fwd, map_bind, run_bind, nativeQuery, bind_map_left, mem_support_bind_iff] at seen
    obtain ⟨d, _, seen⟩ := seen
    rw [Functor.map_map, run_map', nativeQuery, Functor.map_map, support_map] at seen
    obtain ⟨r, _, rfl⟩ := seen
    refine ⟨nextUnused' c req d r sync.1, ?_⟩
    change logs.record who (route msg) r = translatedLogs route (fun _ => []) (byDevice (Signing.advanceLog st (who,msg) r).2)
    rw [byDevice_advance, ← translated_record', ← sync.2]
  · have step : (addressStep route (.inr m)).run st =
        (fun r => (r,st)) <$> ((Requests honest).query (.inr (route m)) : OracleComp (Requests honest) _) := by
      simp [addressStep, StateT.run_lift]
    have fwd : compiled (((Requests honest).query (.inr (route m))) : OracleComp (Requests honest) _) c =
        (fun r => (r,c)) <$> ((Ports honest).query (.inr (route m)) : OracleComp (Ports honest) _) := by
      simp [compiled, forward, StateT.run_lift]
    rw [step, compiled_map', fwd, Functor.map_map, run_map', nativeQuery, Functor.map_map, support_map] at seen
    obtain ⟨r, _, rfl⟩ := seen
    exact sync

theorem addressRun_synced (route : ByteArray → ByteArray) (keys : Fin honest → EnrollmentSecret)
    (Q : OracleComp (Ports honest) B) (st : Signing.PassLog P256Scalar (SignRequest honest)) (c : Cache honest)
    (logs : Logs honest) (sync : PassSynced route st c logs)
    {z : ((B × Signing.PassLog P256Scalar (SignRequest honest)) × Cache honest) × Logs honest}
    (seen : z ∈ support (run keys (compiled (addressRun route Q st) c) logs)) :
    PassSynced route z.1.1.2 z.1.2 z.2 := by
  induction Q using OracleComp.inductionOn generalizing st c logs with
  | pure b =>
    simp only [addressRun, simulateQ_pure, StateT.run_pure, compiled, run, support_pure,
      Set.mem_singleton_iff] at seen
    subst seen
    exact sync
  | query_bind q cont ih =>
    simp only [addressRun, simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at seen
    rw [compiled_bind', run_bind, mem_support_bind_iff] at seen
    obtain ⟨y, hy, rest⟩ := seen
    exact ih y.1.1.1 y.1.1.2 y.1.2 y.2 (addressStep_synced route keys q st c logs sync hy) rest

/-- Original-pass history transport. From an empty forwarding cache and empty
physical logs, every wallet signing request of a pass is forwarded under its routed
bytes. The physical logs are the routed image of the pass's own successful log. -/
theorem walletPass_originalLogs (route : ByteArray → ByteArray) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (world : fixedTape.World) (shake : LocalShakeCache)
    {z : (((A × WalletLog honest) × fixedTape.World × LocalShakeCache) × Cache honest) × Logs honest}
    (seen : z ∈ support (run keys (compiled (walletPass route P world shake) (fun _ => none)) (fun _ => []))) :
    z.2 = translatedLogs route (fun _ => []) (byDevice z.1.1.1.2) := by
  unfold walletPass at seen
  rw [compiled_map', run_map', support_map] at seen
  obtain ⟨z0, h0, rfl⟩ := seen
  have start : PassSynced route ((0 : Nat), ([] : WalletLog honest)) (fun _ => none) (fun _ => []) :=
    ⟨fun _ _ => rfl, by funext i; simp [translatedLogs, byDevice]⟩
  exact (addressRun_synced route keys _ _ _ _ start h0).2

/-- Recombine the original-pass snapshot and the replay-suffix logs of a split run. -/
def recombine (h : RegisteredHistory A honest) : Option A × Logs honest :=
  (h.1.1, h.1.2.append h.2)

/-! ## Lazy and fixed public SHA tables -/

private theorem extendKeyCover' (P : OracleComp Raw A) (small big : List ByteArray)
    (h : IsQueryBoundP P (fun t => Signing.Table.outside small t = true) 0)
    (sub : small ⊆ big) : IsQueryBoundP P (fun t => Signing.Table.outside big t = true) 0 := by
  refine IsQueryBoundP.of_imp (fun t ht => ?_) h
  cases t with
  | inl n => simp [Signing.Table.outside] at ht
  | inr key =>
    simp only [Signing.Table.outside, decide_eq_true_eq] at ht ⊢
    exact fun hm => ht (sub hm)

/-- A pointwise comparison with an additive constant survives a common draw. -/
theorem prEvent_bind_le_add {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ)
    (p : β → Prop) (q : γ → Prop) (ε : ℝ≥0∞)
    (h : ∀ a, Pr{let y ← f a}[p y] ≤ Pr{let y ← g a}[q y] + ε) :
    Pr{let y ← mx >>= f}[p y] ≤ Pr{let y ← mx >>= g}[q y] + ε := by
  let : MeasurableSpace α := ⊤
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
  calc ∫⁻ a, Pr{let y ← f a}[p y] ∂𝒟[mx]
      ≤ ∫⁻ a, (Pr{let y ← g a}[q y] + ε) ∂𝒟[mx] := MeasureTheory.lintegral_mono h
    _ = ∫⁻ a, Pr{let y ← g a}[q y] ∂𝒟[mx] + ε * 𝒟[mx] Set.univ := by
        rw [MeasureTheory.lintegral_add_right _ measurable_const, MeasureTheory.lintegral_const]
    _ ≤ ∫⁻ a, Pr{let y ← g a}[q y] ∂𝒟[mx] + ε :=
        add_le_add le_rfl (mul_le_of_le_one_right' (evalDist_apply_univ_le_one mx))

/-- Compare two programs on the one lazy public SHA table by comparing them at every
fixed table. Both programs share the same finite presampling of the table. -/
theorem tableRun_le_add_of_fixed (P : OracleComp Raw A) (Q : OracleComp Raw B)
    (initial : SharedShaXmd.Cache) (p : A → Prop) (q : B → Prop) (ε : ℝ≥0∞)
    (each : ∀ sha : ByteArray → BindingDigest,
      Pr{let z ← simulateQ (Signing.Table.fixed sha) P}[p z] ≤
        Pr{let z ← simulateQ (Signing.Table.fixed sha) Q}[q z] + ε) :
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial}[p z] ≤
      Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) Q initial}[q z] + ε := by
  obtain ⟨pk, hp⟩ := Signing.Table.finiteKeys (K := ByteArray) (V := BindingDigest) P
  obtain ⟨qk, hq⟩ := Signing.Table.finiteKeys (K := ByteArray) (V := BindingDigest) Q
  let keys := pk ++ qk
  have hp' := extendKeyCover' P pk keys hp (fun _ hx => List.mem_append_left qk hx)
  have hq' := extendKeyCover' Q qk keys hq (fun _ hx => List.mem_append_right pk hx)
  rw [← (Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) P keys 0 initial hp').prEvent_eq p,
    ← (Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) Q keys 0 initial hq').prEvent_eq q]
  exact prEvent_bind_le_add _ _ _ p q ε fun c => each _

/-- A uniform fixed-table event bound survives lazy public SHA sampling. -/
theorem tableRun_le_of_fixed (P : OracleComp Raw A) (initial : SharedShaXmd.Cache)
    (p : A → Prop) (b : ℝ≥0∞)
    (each : ∀ sha : ByteArray → BindingDigest,
      Pr{let z ← simulateQ (Signing.Table.fixed sha) P}[p z] ≤ b) :
    Pr{let z ← Signing.Table.run (fun _ => $ᵗ BindingDigest) P initial}[p z] ≤ b := by
  obtain ⟨keys, covers⟩ := Signing.Table.finiteKeys (K := ByteArray) (V := BindingDigest) P
  rw [← (Signing.Table.fixedTableFrom (fun _ => $ᵗ BindingDigest) P keys 0 initial covers).prEvent_eq p]
  exact prEvent_bind_le_of_forall_le _ _ _ fun c => each _

/-- Private coins drawn before any table query commute with the lazy table. -/
theorem tableRun_liftComp_bind (X : ProbComp A) (f : A → OracleComp Raw B) (initial : SharedShaXmd.Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) (liftComp X Raw >>= f) initial =
      X >>= fun a => Signing.Table.run (fun _ => $ᵗ BindingDigest) (f a) initial := by
  induction X using OracleComp.inductionOn with
  | pure a => simp
  | query_bind n cont ih =>
    rw [liftComp_bind, liftComp_liftM_query, bind_assoc, bind_assoc]
    change Prod.fst <$> (simulateQ (Signing.Table.impl fun _ => $ᵗ BindingDigest)
      (liftM ((Raw).query (.inl n)) >>= _)).run initial = _
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    change Prod.fst <$> (((StateT.lift (liftM (unifSpec.query n)) : StateT SharedShaXmd.Cache ProbComp _).run initial) >>= _) = _
    rw [StateT.run_lift]
    simp only [Signing.Table.run, map_bind, bind_assoc, pure_bind] at ih ⊢
    exact bind_congr fun r => ih r

/-! ## Copies of private helpers from `AnonymousRegisteredNativeCollision` -/

private noncomputable def fixedBaseWallet (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (shake : LocalShakeCache) (logs : Logs honest) :=
  fixedRun sha keys (simulateQ (translatePort (replayAddress 0)) (localRun P shake)) logs

private theorem fixedBaseWallet_bind (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (WalletClient honest) A) (next : A → OracleComp (WalletClient honest) B)
    (shake : LocalShakeCache) (logs : Logs honest) :
    fixedBaseWallet sha keys (P >>= next) shake logs = (fixedBaseWallet sha keys P shake logs >>= fun z =>
      fixedBaseWallet sha keys (next z.1.1) z.1.2 z.2) := by
  simp only [fixedBaseWallet,localRun,simulateQ_bind,StateT.run_bind,fixedBind]

private theorem fixedBaseWallet_sha (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (m : ByteArray) (shake : LocalShakeCache) (logs : Logs honest) :
    fixedBaseWallet sha keys ((WalletClient honest).query (.inr (.inl (.inl m)))) shake logs =
      pure ((sha (replayAddress 0 m),shake),logs) := by
  simp only [fixedBaseWallet, localRun, simulateQ_spec_query, localStep, StateT.run_lift, simulateQ_bind,
    translatePort, simulateQ_pure, fixedBind, fixedPure]
  change ((fixedRun sha keys ((Ports honest).query (.inr (replayAddress 0 m))) logs) >>= _) = _
  rw [readSHA, pure_bind]

private def acceptanceDigest {G1 : Type} {L limbs : Nat} (sha : ByteArray → BindingDigest)
    (observation : Search.Observation G1 L limbs) : Prop :=
  ∀ a, observation.accepted = some a → a.digest = sha (replayAddress 0 a.view.target.message)

private theorem baseObservation_digest {PK Nonce G1 : Type} {L limbs : Nat}
    (read : Mode1Reader PK Nonce G1 L limbs) (p : Profile) (pk : PK) (n : Nonce) (wire : ByteArray)
    (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (shake : LocalShakeCache) (logs : Logs honest)
    {z : (Search.Observation G1 L limbs × LocalShakeCache) × Logs honest}
    (seen : z ∈ support (fixedBaseWallet sha keys
      (simulateQ Search.verifierPort (Search.observationRead read p pk n wire)) shake logs)) :
    acceptanceDigest sha z.1.1 := by
  simp only [Search.observationRead, simulateQ_bind, fixedBaseWallet_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨⟨view,cache⟩,history⟩,_,after⟩ := seen
  cases view with
  | none =>
    simp only [simulateQ_pure, fixedBaseWallet, localRun, StateT.run_pure, fixedPure,
      support_pure, Set.mem_singleton_iff] at after
    subst z
    simp [acceptanceDigest]
  | some view =>
    change z ∈ support (fixedBaseWallet sha keys
      (((WalletClient honest).query (.inr (.inl (.inl view.target.message))) : OracleComp (WalletClient honest) _) >>=
        fun digest => pure ⟨wire,some ⟨view,digest⟩⟩) cache history) at after
    rw [fixedBaseWallet_bind, fixedBaseWallet_sha, pure_bind] at after
    simp only [fixedBaseWallet, localRun, simulateQ_pure, StateT.run_pure, fixedPure, support_pure,
      Set.mem_singleton_iff] at after
    subst z
    intro acc eq
    cases eq
    rfl


private theorem retainedAfterOriginal {D : Type} {limbs : Nat} (reps : Nat)
    (P : OracleComp (WalletClient honest) D) (pick : Nat → List (D × WalletLog honest) → ReplayPass limbs)
    (T j : Nat) (first : D × WalletLog honest) (previous : List (D × WalletLog honest))
    (tape : fixedTape.World) (shake : LocalShakeCache)
    {out : List (D × WalletLog honest) × fixedTape.World × LocalShakeCache}
    (seen : out ∈ support (allPasses reps P pick T j (previous ++ [first]) tape shake)) :
    out.1.getLast? = some first := by
  induction T generalizing j previous tape shake with
  | zero =>
    simp only [allPasses,support_pure,Set.mem_singleton_iff] at seen
    simp [seen]
  | succ k ih =>
    simp only [allPasses,mem_support_bind_iff] at seen
    obtain ⟨route,_,⟨row,tape',shake'⟩,_,after⟩ := seen
    exact ih _ (row::previous) tape' shake' after

private theorem register_honest {controlled : Nat} (pub : Fin honest → PublicKey) (ck : Fin controlled → PublicKey)
    (registry : Registry honest controlled) (h : register pub ck = some registry) (i : Fin honest) :
    registry.publicKey (.inl i) = pub i := by
  unfold register at h
  dsimp only at h
  split at h
  · cases h
    rfl
  · cases h

section RegisteredSplit
variable {controlled limbs N L width : Nat} {State Nonce : Type} [SampleableType Nonce]
variable (base : BbsEphRequest limbs N L) (I : Issuer BLSScalar BlsG1 L)
variable (v : PreNonceVerifier BlsG1 TomPoint (SelectedOutput base) limbs N L base.transfer I base.pedersen)
variable (parsed : ParsedBindingTail base.pedersen v)
variable (req : Profile → I.PK → ByteArray → AnnexPresentationRequest)
variable (full : Profile → I.PK → ByteArray → ByteArray → OracleComp VerifierReads (Option Octets))
variable (schema : Schema L width limbs)
variable (choose : (Fin honest → PublicKey) → OracleComp MixedPublicReads (Fin controlled → PublicKey))
variable (pre : I.PK → (Owner honest controlled → PublicKey) → OracleComp (IssueClient honest controlled L BlsG1) State)
variable (wallet : State → Nonce → OracleComp (WalletClient honest) ByteArray) (encode : Nonce → ByteArray)

local notation "Row" => LayoutRow base × WalletLog honest

omit [SampleableType Nonce] in
theorem registeredRows_eq_split (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S → Prefix128)
    (shake : LocalShakeCache) :
    registeredRows base I v parsed req full p pk n P S T U V words shake =
      (walletPass (replayAddress 0) (registeredRow base I v parsed req full p pk n P) fixedTape.empty shake >>=
        fun z => registeredReplaySuffix base I v parsed req full p pk n P S T U V words z.1 z.2.1 z.2.2) := by
  have count : passCount p limbs S T U V = Nat.succ (replayPassCount p limbs S T U V) := by
    simp [passCount, replayPassCount, Nat.add_comm]
  unfold registeredRows
  rw [count]
  simp only [allPasses]
  rfl

/-- The actual registered evidence client, run from empty physical logs, is
the split run with its original-pass snapshot and replay-suffix logs
recombined. Every query, reply, cache and continuation is shared. -/
theorem registeredReplayClient_split (p : Profile) (S T U V : Nat) (keys : Fin honest → EnrollmentSecret) :
    run keys (registeredReplayClient base I v parsed req full schema choose pre encode wallet p S T U V
      (honestPublicKey ∘ keys)) (fun _ => []) =
    recombine <$> registeredReplaySplit base I v parsed req full schema choose pre wallet encode p S T U V keys := by
  have silent : IsQueryBoundP (simulateQ (translatePort (replayAddress 0)) (localRun
      (registeredSetup (Nonce := Nonce) I schema choose pre (honestPublicKey ∘ keys)) (fun _ => none)))
      (fun q => nativeSignCost q = true) 0 :=
    registeredPrefixPorts_noSigning I schema choose pre _
  unfold registeredReplayClient registeredReplaySplit
  rw [run_bind, run_noSigning keys _ _ silent]
  simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
  apply bind_congr
  rintro ⟨⟨_ | ⟨st,n,reads⟩, shake⟩, logs⟩
  · simp only [run, simulateQ_pure, StateT.run_pure]
    rfl
  · simp only
    rw [run_bind, run_liftComp]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    apply bind_congr
    intro words
    rw [registeredRows_eq_split, compiled_bind', run_bind, run_bind]
    simp only [bind_assoc]
    apply bind_congr
    rintro ⟨⟨⟨row,tape,cache⟩,memo⟩,before⟩
    simp only
    have snap := run_fromSnapshot keys (compiled (registeredReplaySuffix base I v parsed req full p st.issuerKey
      (encode n) (wallet st.walletState n) S T U V words row tape cache) memo) before (fun _ => [])
    rw [show before.append (fun _ => []) = before from funext fun i => List.append_nil (before i)] at snap
    rw [snap]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply, run, simulateQ_pure,
      StateT.run_pure]
    apply bind_congr
    intro x
    exact (pure_bind _ _).symm

omit [SampleableType Nonce] in
private theorem nativeRow_digest (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (shake : LocalShakeCache) (history : Logs honest)
    {z : (LayoutRow base × LocalShakeCache) × Logs honest}
    (seen : z ∈ support (fixedBaseWallet sha keys (registeredRow base I v parsed req full p pk n P) shake history)) :
    acceptanceDigest sha z.1.1.original := by
  simp only [registeredRow, fixedBaseWallet_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨⟨wire,_⟩,_⟩,_,⟨⟨⟨observation,_⟩,_⟩,hObservation,⟨⟨⟨checked,_⟩,_⟩,_,after⟩⟩⟩ := seen
  have digest := baseObservation_digest _ _ _ _ _ _ _ _ _ hObservation
  cases checked with
  | none =>
    simp only [fixedBaseWallet, localRun, simulateQ_pure, StateT.run_pure, fixedPure, support_pure,
      Set.mem_singleton_iff] at after
    subst z
    exact digest
  | some obs =>
    rw [fixedBaseWallet_bind, mem_support_bind_iff] at after
    obtain ⟨_,_,h⟩ := after
    simp only [fixedBaseWallet, localRun, simulateQ_pure, StateT.run_pure, fixedPure, support_pure,
      Set.mem_singleton_iff] at h
    subst z
    exact digest

omit [SampleableType Nonce] in
private theorem firstRegisteredRow_digest (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (shake : LocalShakeCache) (history : Logs honest)
    {z : (((Row × fixedTape.World × LocalShakeCache) × Cache honest) × Logs honest)}
    (seen : z ∈ support (fixedRun sha keys (compiled (walletPass (replayAddress 0)
      (registeredRow base I v parsed req full p pk n P) fixedTape.empty shake) (fun _ => none)) history)) :
    acceptanceDigest sha z.1.1.1.1.original := by
  have inside : ((z.1.1.1.1,z.1.1.2.2),z.2) ∈ support (fixedBaseWallet sha keys
      (registeredRow base I v parsed req full p pk n P) shake history) := by
    unfold fixedBaseWallet
    rw [← walletPass_original]
    rw [support_map]
    exact ⟨z,seen,rfl⟩
  exact nativeRow_digest base I v parsed req full p pk n P sha keys shake history inside

/-- Every reached registered setup stores the honest public keys for the honest owners. -/
theorem registeredSetup_registry (pub : Fin honest → PublicKey)
    {st : PublicPrefix schema I.PK BlsG1 State honest controlled} {n : Nonce} {reads : List PrefixHashRead}
    {shake : LocalShakeCache}
    (seen : (some (st,n,reads), shake) ∈ support (simulateQ (translatePort (replayAddress 0))
      (localRun (registeredSetup (Nonce := Nonce) I schema choose pre pub) (fun _ => none)))) (i : Fin honest) :
    st.registry.publicKey (.inl i) = pub i := by
  have inner := reached_of_simulateQ_run _ _ _ (reached_of_simulateQ _ _ seen)
  simp only at inner
  unfold registeredSetup at inner
  rw [mem_support_bind_iff] at inner
  obtain ⟨⟨prepared, reads'⟩, hprep, after⟩ := inner
  cases prepared with
  | none => simp at after
  | some q =>
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq, Prod.mk.injEq] at after
    obtain ⟨_, _, rfl, _, _⟩ := after
    have pub' : some st ∈ support (publicPrefix I schema choose pre pub) := by
      rw [← recordPrefix_forget (publicPrefix I schema choose pre pub), support_map]
      exact ⟨_, reached_of_simulateQ _ _ hprep, rfl⟩
    unfold publicPrefix at pub'
    rw [mem_support_bind_iff] at pub'
    obtain ⟨ck, _, rest⟩ := pub'
    cases hreg : register pub ck with
    | none => simp [hreg] at rest
    | some registry =>
      simp only [hreg, mem_support_bind_iff, support_pure, Set.mem_singleton_iff, Option.some.injEq] at rest
      obtain ⟨key, _, ⟨state, issued⟩, _, rfl⟩ := rest
      exact register_honest pub ck registry hreg i

/-- Facts about every reached output of the split run at a fixed SHA table. The
honest owners carry the honest public keys, the accepted digest is the SHA reply at
the original-pass address of the accepted message, and the original-pass snapshot is
the routed image of the retained original logs, key by key. -/
theorem registeredReplaySplit_fixedReached (p : Profile) (S T U V : Nat) (keys : Fin honest → EnrollmentSecret)
    (sha : ByteArray → BindingDigest)
    {h : RegisteredHistory (RegisteredEvidence schema base I.PK Nonce honest controlled) honest}
    (seen : h ∈ support (simulateQ (Signing.Table.fixed sha)
      (registeredReplaySplit base I v parsed req full schema choose pre wallet encode p S T U V keys)))
    {e : RegisteredEvidence schema base I.PK Nonce honest controlled} (he : h.1.1 = some e) :
    (∀ i, e.original.registry.publicKey (.inl i) = honestPublicKey (keys i)) ∧
    (∀ acc, e.original.accepted = some acc → acc.digest = sha (replayAddress 0 acc.view.target.message)) ∧
    h.1.2 = translatedLogs (replayAddress 0) (fun _ => []) e.original.originalLogs := by
  unfold registeredReplaySplit at seen
  rw [simulateQ_bind, mem_support_bind_iff] at seen
  obtain ⟨⟨⟨ctx, shake⟩, l0⟩, hsetup, seen⟩ := seen
  cases ctx with
  | none =>
    dsimp only at seen
    have hz := eq_of_mem_support_pure (reached_of_simulateQ _ _ seen)
    rw [hz] at he
    cases he
  | some prefixData =>
    obtain ⟨st, n, reads⟩ := prefixData
    simp only [simulateQ_bind, Signing.simulateQ_fixed_liftCoins, mem_support_bind_iff] at seen
    obtain ⟨words, _, ⟨⟨⟨row,tape,cache⟩,memo⟩,before⟩, h1, rest⟩ := seen
    obtain ⟨⟨after, suffix⟩, h2, hpure⟩ := rest
    have hz := eq_of_mem_support_pure (reached_of_simulateQ _ _ hpure)
    subst hz
    have setupSeen := reached_of_simulateQ_run _ _ _ (fixedRun_reached sha keys _ _ hsetup)
    have afterSeen := reached_of_simulateQ_run _ _ _
      (reached_of_simulateQ_run _ _ _ (fixedRun_reached sha keys _ _ h2))
    have last := retainedAfterOriginal (honest := honest) base.transfer.reps _ _ _ _ row [] tape cache afterSeen
    simp only [registeredEvidence, last, Option.bind_some, bind, pure, Option.some.injEq] at he
    subst he
    refine ⟨registeredSetup_registry I schema choose pre (honestPublicKey ∘ keys) setupSeen,
      firstRegisteredRow_digest base I v parsed req full p st.issuerKey (encode n) (wallet st.walletState n)
        sha keys shake (fun _ => []) h1, ?_⟩
    exact walletPass_originalLogs (replayAddress 0) keys _ fixedTape.empty shake (fixedRun_reached sha keys _ _ h1)

/-- The selected original message has no original signing record, but a
physical signature at its point appeared in the complete challenger log. -/
def registeredPhysicalReplayPoint
    (z : Option (RegisteredEvidence schema base I.PK Nonce honest controlled) × Logs honest) : Prop :=
  ∃ e accepted, ∃ who : Fin honest, z.1 = some e ∧ e.original.accepted = some accepted ∧
    Signing.MessageFresh (e.original.originalLogs who) accepted.view.target.message ∧
    Signing.PointSeen p256Generator (e.original.registry.publicKey (.inl who)).val
      (fun _ => InnerDigestSigning.p256Representative accepted.digest)
      (MultiUser.baseAcceptance accepted).view.target (z.2 who)

/-- The corresponding event restricted to signing calls after the first pass. -/
def registeredSplitReplayPoint
    (h : RegisteredHistory (RegisteredEvidence schema base I.PK Nonce honest controlled) honest) : Prop :=
  ∃ e accepted, ∃ who : Fin honest, h.1.1 = some e ∧ e.original.accepted = some accepted ∧
    Signing.PointSeen p256Generator (e.original.registry.publicKey (.inl who)).val
      (fun _ => InnerDigestSigning.p256Representative accepted.digest)
      (MultiUser.baseAcceptance accepted).view.target (h.2 who)

/- Freshness in the original logical log forces a point match in the
complete physical log to have arisen during the replay suffix. -/
omit [SampleableType Nonce] in
theorem registeredPhysicalReplayPoint_split
    (h : RegisteredHistory (RegisteredEvidence schema base I.PK Nonce honest controlled) honest)
    (before : ∀ e, h.1.1 = some e →
      h.1.2 = translatedLogs (replayAddress 0) (fun _ => []) e.original.originalLogs)
    (point : registeredPhysicalReplayPoint base I schema (recombine h)) :
    registeredSplitReplayPoint base I schema h := by
  obtain ⟨e, accepted, who, he, ha, fresh, hit⟩ := point
  refine ⟨e, accepted, who, he, ha, ?_⟩
  change Signing.PointSeen p256Generator (e.original.registry.publicKey (.inl who)).val
    (fun _ => InnerDigestSigning.p256Representative accepted.digest)
    (MultiUser.baseAcceptance accepted).view.target ((h.1.2.append h.2) who) at hit
  rw [before e he] at hit
  obtain ⟨entry, member, matchPoint⟩ := hit
  change entry ∈ (e.original.originalLogs who).map
    (fun z => (replayAddress 0 z.1, z.2)) ++ h.2 who at member
  rcases List.mem_append.mp member with old | later
  · obtain ⟨v, hv, eq⟩ := List.mem_map.mp old
    rw [← eq] at matchPoint
    have same : replayAddress 0 v.1 = replayAddress 0 accepted.view.target.message := by
      simpa only [MultiUser.baseAcceptance] using matchPoint.1
    exact (fresh ⟨v, hv, ((replayAddress_eq_iff 0 0 v.1 accepted.view.target.message).mp same).2⟩).elim
  · exact ⟨entry, later, matchPoint⟩

/-- At a fixed SHA table, the point event on the actual full physical log
is the replay-suffix event on the same execution. -/
theorem registeredReplaySplit_fixedPointTransport (p : Profile) (S T U V : Nat)
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    {h : RegisteredHistory (RegisteredEvidence schema base I.PK Nonce honest controlled) honest}
    (seen : h ∈ support (simulateQ (Signing.Table.fixed sha)
      (registeredReplaySplit base I v parsed req full schema choose pre wallet encode p S T U V keys)))
    (point : registeredPhysicalReplayPoint base I schema (recombine h)) :
    registeredSplitReplayPoint base I schema h := by
  apply registeredPhysicalReplayPoint_split base I schema h (point := point)
  intro e he
  exact (registeredReplaySplit_fixedReached base I v parsed req full schema choose pre wallet encode
    p S T U V keys sha seen he).2.2

omit [SampleableType Nonce] in
private theorem registeredEvidence_last_original (p : Profile)
    (st : PublicPrefix schema I.PK BlsG1 State honest controlled) (n : Nonce)
    (reads : List PrefixHashRead) (rows : List Row) (row : Row)
    (last : rows.getLast? = some row)
    {e : RegisteredEvidence schema base I.PK Nonce honest controlled}
    (he : registeredEvidence base I schema p st n reads rows = some e) :
    e.original.registry = st.registry ∧ e.original.accepted = row.1.original.accepted := by
  simp only [registeredEvidence, last, Option.bind_some, bind, pure, Option.some.injEq] at he
  subst e
  exact ⟨rfl, rfl⟩

/-- Only the later physical replay passes are charged by the suffix bound. -/
theorem registeredReplaySuffix_signBudget (p : Profile) (pk : I.PK) (n : ByteArray)
    (P : OracleComp (WalletClient honest) ByteArray) (S T U V : Nat) (words : Fin S -> Prefix128)
    (row : Row) (tape : fixedTape.World) (shake : LocalShakeCache) (memo : Cache honest)
    (s : Nat) (budget : IsQueryBoundP P (fun q => baseCost Sum.isRight q = true) s) :
    IsQueryBoundP (compiled (registeredReplaySuffix base I v parsed req full p pk n P S T U V words row tape shake) memo)
      (fun q => nativeSignCost q = true) (replayPassCount p limbs S T U V * s) := by
  apply compiled_signBudget
  unfold registeredReplaySuffix
  apply allPasses_signBudget
  exact registeredRow_signBudget base I v parsed req full p pk n P s budget

omit [SampleableType Nonce] in
private theorem splitPoint_implies_any (p : Profile) (sha : ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret)
    (st : PublicPrefix schema I.PK BlsG1 State honest controlled) (n : Nonce)
    (reads : List PrefixHashRead) (rows : List Row) (row : Row)
    (before suffix : Logs honest) (acc : RetainedAcceptance BlsG1 L limbs)
    (last : rows.getLast? = some row) (hacc : row.1.original.accepted = some acc)
    (registry : ∀ i, st.registry.publicKey (.inl i) = honestPublicKey (keys i))
    (digest : acc.digest = sha (replayAddress 0 acc.view.target.message))
    (hit : registeredSplitReplayPoint base I schema
      ((registeredEvidence base I schema p st n reads rows, before), suffix)) :
    AnyReplayPoint keys (InnerDigestSigning.p256Representative ∘ sha)
      (MultiUser.baseAcceptance acc).view.target suffix := by
  obtain ⟨e, accepted, who, he, ha, point⟩ := hit
  have original := registeredEvidence_last_original base I schema p st n reads rows row last he
  rw [original.2, hacc] at ha
  cases ha
  refine ⟨who, ?_⟩
  simpa [Signing.PointSeen, Signing.PointMatches, MultiUser.baseAcceptance,
    original.1, registry who, digest, Function.comp_apply] using point

theorem registeredReplaySplit_fixedCollision (p : Profile) (S T U V s : Nat)
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (budget : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let h ← simulateQ (Signing.Table.fixed sha) (registeredReplaySplit base I v parsed req full schema choose pre wallet encode p S T U V keys)}[registeredSplitReplayPoint base I schema h] ≤
      (replayPassCount p limbs S T U V * s) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  unfold registeredReplaySplit
  simp only [simulateQ_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  rintro ⟨⟨ctx, shake⟩, logs⟩ hsetup
  cases ctx with
  | none =>
    change Pr{let x ← simulateQ (Signing.Table.fixed sha) (pure ((none, fun _ => []), fun _ => []))}[registeredSplitReplayPoint base I schema x] ≤ _
    apply (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ (by
      intro x hx hit
      have eq := eq_of_mem_support_pure (reached_of_simulateQ _ _ hx)
      subst x
      obtain ⟨e, accepted, who, he, _⟩ := hit
      cases he))).trans zero_le
  | some d =>
    rcases d with ⟨st, n, reads⟩
    simp only [simulateQ_bind, Signing.simulateQ_fixed_liftCoins]
    apply prEvent_bind_le_of_forall_le_of_support
    intro words _
    apply prEvent_bind_le_of_forall_le_of_support
    rintro ⟨⟨⟨row, tape, cache⟩, memo⟩, before⟩ hfirst
    let P := fixedRun sha keys (compiled (registeredReplaySuffix base I v parsed req full p
      st.issuerKey (encode n) (wallet st.walletState n) S T U V words row tape cache) memo) (fun _ => [])
    let f : (((List Row × fixedTape.World × LocalShakeCache) × Cache honest) × Logs honest) →
        RegisteredHistory (RegisteredEvidence schema base I.PK Nonce honest controlled) honest :=
      fun z => ((registeredEvidence base I schema p st n reads z.1.1.1, before), z.2)
    have hProg : (P >>= fun z => simulateQ (Signing.Table.fixed sha) (pure (f z))) = f <$> P := by
      simp only [simulateQ_pure, bind_pure_comp]
    change Pr{let x ← (P >>= fun z => simulateQ (Signing.Table.fixed sha) (pure (f z)))}[registeredSplitReplayPoint base I schema x] ≤ _
    rw [hProg, prEvent_map]
    have lastOf : ∀ z ∈ support P, z.1.1.1.getLast? = some row := by
      intro z hz
      have afterSeen := reached_of_simulateQ_run _ _ _
        (reached_of_simulateQ_run _ _ _ (fixedRun_reached sha keys _ _ hz))
      exact retainedAfterOriginal (honest := honest) base.transfer.reps _ _ _ _ row [] tape cache afterSeen
    have setupSeen := reached_of_simulateQ_run _ _ _ (fixedRun_reached sha keys _ _ hsetup)
    have registry : ∀ i, st.registry.publicKey (.inl i) = honestPublicKey (keys i) :=
      registeredSetup_registry I schema choose pre (honestPublicKey ∘ keys) setupSeen
    cases hacc : row.1.original.accepted with
    | none =>
      apply (le_of_eq (prEvent_eq_zero_of_forall_mem_support P _ (by
        intro z hz hit
        obtain ⟨e, accepted, who, he, ha, _⟩ := hit
        have original := registeredEvidence_last_original base I schema p st n reads z.1.1.1 row (lastOf z hz) he
        rw [original.2, hacc] at ha
        cases ha))).trans zero_le
    | some acc =>
      have digest : acc.digest = sha (replayAddress 0 acc.view.target.message) :=
        firstRegisteredRow_digest base I v parsed req full p st.issuerKey (encode n)
          (wallet st.walletState n) sha keys shake (fun _ => []) hfirst acc hacc
      have mono : Pr{let z ← P}[registeredSplitReplayPoint base I schema (f z)] ≤
          Pr{let z ← P}[AnyReplayPoint keys (InnerDigestSigning.p256Representative ∘ sha)
            (MultiUser.baseAcceptance acc).view.target z.2] := by
        apply prEvent_mono_of_support
        intro z hz hit
        exact splitPoint_implies_any base I schema p sha keys st n reads z.1.1.1 row before z.2 acc
          (lastOf z hz) hacc registry digest hit
      simpa only [Nat.cast_mul] using mono.trans (fixedNative_replayCollision sha keys (MultiUser.baseAcceptance acc).view.target
        (compiled (registeredReplaySuffix base I v parsed req full p st.issuerKey (encode n)
          (wallet st.walletState n) S T U V words row tape cache) memo)
        (replayPassCount p limbs S T U V * s)
        (registeredReplaySuffix_signBudget base I v parsed req full
          p st.issuerKey (encode n) (wallet st.walletState n) S T U V words row tape cache memo s
          (budget st.walletState n)))

/-- At every fixed public SHA table, the point event in the actual registered
client is charged to the replay suffix of that very client run. -/
theorem registeredReplayClient_fixedCollision (p : Profile) (S T U V s : Nat)
    (keys : Fin honest → EnrollmentSecret) (sha : ByteArray → BindingDigest)
    (budget : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let z ← simulateQ (Signing.Table.fixed sha) (run keys (registeredReplayClient base I v parsed req full schema choose pre encode wallet p S T U V (honestPublicKey ∘ keys)) (fun _ => []))}[registeredPhysicalReplayPoint base I schema z] ≤
      (replayPassCount p limbs S T U V * s) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  rw [registeredReplayClient_split]
  simp only [simulateQ_map, prEvent_map]
  have mono : Pr{let h ← simulateQ (Signing.Table.fixed sha) (registeredReplaySplit base I v parsed req full schema choose pre wallet encode p S T U V keys)}[registeredPhysicalReplayPoint base I schema (recombine h)] ≤
      Pr{let h ← simulateQ (Signing.Table.fixed sha) (registeredReplaySplit base I v parsed req full schema choose pre wallet encode p S T U V keys)}[registeredSplitReplayPoint base I schema h] := by
    apply prEvent_mono_of_support
    intro h hh point
    exact registeredReplaySplit_fixedPointTransport base I v parsed req full schema choose pre wallet encode
      p S T U V keys sha hh point
  exact mono.trans (registeredReplaySplit_fixedCollision base I v parsed req full schema choose pre wallet encode
    p S T U V s keys sha budget)

/-- The collision loss is scored on the actual registered evidence run, with
its sampled honest enrollment keys and lazy public SHA table. -/
theorem registeredEvidenceRun_replayCollision
    (schema' : Schema L base.transfer.bx limbs) (encodeNonce : Nonce → AnnexVerifierNonce)
    (p : Profile) (S T U V s : Nat)
    (budget : ∀ st n, IsQueryBoundP (wallet st n) (fun q => baseCost Sum.isRight q = true) s) :
    Pr{let z ← Search.registeredEvidenceRun base I v parsed req full schema' choose pre wallet encodeNonce p S T U V}[registeredPhysicalReplayPoint base I schema' z] ≤
      (replayPassCount p limbs S T U V * s) * (2 / ((p256Order - 9 : Nat) : ℝ≥0∞)) := by
  unfold Search.registeredEvidenceRun
  apply prEvent_bind_le_of_forall_le_of_support
  intro keys _
  apply tableRun_le_of_fixed
  intro sha
  exact registeredReplayClient_fixedCollision base I v parsed req full schema' choose pre wallet
    (fun n => (encodeNonce n).val) p S T U V s keys sha budget

end RegisteredSplit

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
