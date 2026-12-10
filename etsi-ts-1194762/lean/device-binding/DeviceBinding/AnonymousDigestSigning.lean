-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSigningFramed
import DeviceBinding.AnonymousSearchSigning

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon

set_option maxRecDepth 8192
set_option linter.unusedSimpArgs false

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

variable {honest : Nat} {A B : Type}

structure Request (h : Nat) where
  ordinal : Nat
  who : Fin h
  logical : ByteArray
  physical : ByteArray

abbrev Key (h : Nat) := Nat × Fin h × ByteArray × BindingDigest
abbrev Reply := Search.Response
abbrev Cache (h : Nat) := Signing.Table.Cache (Key h) Reply
abbrev Requests (h : Nat) := (unifSpec + (Request h →ₒ Reply)) + (ByteArray →ₒ BindingDigest)
abbrev Responses (h : Nat) := Signing.Table.Spec (Key h) Reply

def Request.key (req : Request honest) (digest : BindingDigest) : Key honest :=
  (req.ordinal,req.who,req.logical,digest)

/-- The client reads the physical digest through the public SHA port. It
forwards the ordinary physical bytes to the chosen signer only on a cache
miss, and caches refusals and successful replies alike. -/
noncomputable def forward : QueryImpl (Requests honest) (StateT (Cache honest) (OracleComp (Ports honest)))
  | .inl (.inl n) => StateT.lift ((Ports honest).query (.inl (.inl n)))
  | .inr msg => StateT.lift ((Ports honest).query (.inr msg))
  | .inl (.inr req) => fun c => do
    let digest ← (Ports honest).query (.inr req.physical)
    let k := req.key digest
    match c k with
    | some r => pure (r,c)
    | none =>
      let r ← (Ports honest).query (.inl (.inr (req.who,req.physical)))
      pure (r,Function.update c k (some r))

noncomputable def compiled (P : OracleComp (Requests honest) A) (c : Cache honest) :=
  (simulateQ forward P).run c

/-- At fixed SHA, each distinct logical address and digest has its own
randomized ECDSA draw. Its law depends only on the handle and digest. -/
noncomputable def draw (keys : Fin honest → EnrollmentSecret) (k : Key honest) : ProbComp Reply :=
  Signing.randomizedSign p256XModOrder p256Generator (keys k.2.1).val
    (InnerDigestSigning.p256Representative k.2.2.2)

/-- The analytical client reproduces both its forwarding cache and the full
physical log, including a physical entry exactly when a cache miss succeeds. -/
def model (sha : ByteArray → BindingDigest) :
    QueryImpl (Requests honest) (StateT (Cache honest × Logs honest) (OracleComp (Responses honest)))
  | .inl (.inl n) => StateT.lift ((Responses honest).query (.inl n))
  | .inr msg => fun st => pure (sha msg,st)
  | .inl (.inr req) => fun st => do
    let k := req.key (sha req.physical)
    match st.1 k with
    | some r => pure (r,st)
    | none =>
      let r ← (Responses honest).query (.inr k)
      pure (r,Function.update st.1 k (some r),st.2.record req.who req.physical r)

def analytical (sha : ByteArray → BindingDigest) (P : OracleComp (Requests honest) A)
    (c : Cache honest) (logs : Logs honest) : OracleComp (Responses honest) ((A × Cache honest) × Logs honest) :=
  (fun z => ((z.1,z.2.1),z.2.2)) <$> (simulateQ (model sha) P).run (c,logs)

private noncomputable def fixedRun (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (logs : Logs honest) :=
  simulateQ (Signing.Table.fixed sha) (run keys P logs)

private theorem fixedBind (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Ports honest) A) (N : A → OracleComp (Ports honest) B) (logs : Logs honest) :
    fixedRun sha keys (P >>= N) logs = (fixedRun sha keys P logs >>= fun z => fixedRun sha keys (N z.1) z.2) := by
  simp only [fixedRun, run_bind, simulateQ_bind]

private theorem readSHA (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (m : ByteArray) (logs : Logs honest) :
    fixedRun sha keys (((Ports honest).query (.inr m)) : OracleComp (Ports honest) _) logs = pure (sha m,logs) := by
  simp only [fixedRun,run,simulateQ_spec_query,StateT.run,step,answer,updated,raw,simulateQ_map,Signing.Table.fixed,map_pure]

private theorem sign (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (req : Request honest) (logs : Logs honest) :
    fixedRun sha keys (((Ports honest).query (.inl (.inr (req.who,req.physical)))) : OracleComp (Ports honest) _) logs =
      (fun r => (r,logs.record req.who req.physical r)) <$> draw keys (req.key (sha req.physical)) := by
  simp only [fixedRun,run,simulateQ_spec_query,step,StateT.run,simulateQ_map,answer,updated,raw,
    simulateQ_bind,Signing.Table.fixed,pure_bind,Signing.simulateQ_fixed_liftCoins]
  rfl

private theorem fixedCoin (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (n : Nat) (logs : Logs honest) :
    fixedRun sha keys (((Ports honest).query (.inl (.inl n))) : OracleComp (Ports honest) _) logs =
      (fun r => (r,logs)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
  rfl

private theorem fixedPure (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (a : A) (logs : Logs honest) : fixedRun sha keys (pure a) logs = pure (a,logs) := rfl

private theorem missStep (keys : Fin honest → EnrollmentSecret) (k : Key honest) (c : Cache honest)
    (miss : c k = none) :
    ((Signing.Table.impl (draw keys) (.inr k)).run c) =
      (fun r => (r,Function.update c k (some r))) <$> draw keys k := by
  simp only [Signing.Table.impl, StateT.run, miss]
  rfl

/-- At any starting cache and physical history, the concrete byte-signing
client and the analytical digest-indexed response table agree jointly on
output, cache and the entire per-handle physical signing history. -/
theorem compiled_fixed (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Requests honest) A) (c : Cache honest) (logs : Logs honest) :
    simulateQ (Signing.Table.fixed sha) (run keys (compiled P c) logs) =
      Signing.Table.run (draw keys) (analytical sha P c logs) c := by
  change fixedRun sha keys (compiled P c) logs = _
  induction P using OracleComp.inductionOn generalizing c logs with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [compiled, simulateQ_bind, simulateQ_spec_query, StateT.run_bind, fixedBind] at ih ⊢
    simp only [analytical, Signing.Table.run, simulateQ_bind, simulateQ_spec_query, StateT.run_bind,
      simulateQ_map, StateT.run_map, map_bind] at ih ⊢
    rcases q with (n | req) | m
    · simp only [forward, model, StateT.run_lift, fixedBind, fixedPure, fixedCoin, bind_map_left, pure_bind,
        simulateQ_bind, simulateQ_spec_query, StateT.run_bind, Signing.Table.impl, bind_assoc,
        simulateQ_pure, StateT.run_pure, map_bind]
      rw [fixedCoin sha keys n logs, bind_map_left]
      exact bind_congr fun r => ih r c logs
    · let k := req.key (sha req.physical)
      cases h : c k with
      | some r =>
        dsimp only [k] at h
        simp only [forward, fixedPure, bind_assoc, StateT.run, fixedBind, readSHA, model, h, pure_bind, simulateQ_pure,
          StateT.run_pure, map_bind, k, bind_assoc, pure_bind] at *
        exact ih r c logs
      | none =>
        have outer : (model sha (.inl (.inr req))).run (c,logs) =
            (fun r => (r,Function.update c k (some r),logs.record req.who req.physical r)) <$>
            ((Responses honest).query (.inr k) : OracleComp (Responses honest) _) := by
          simp only [model, StateT.run, ← map_eq_bind_pure_comp, h, k] at *
          rfl
        let routed := fun r => (r,Function.update c k (some r),logs.record req.who req.physical r)
        have sample : (simulateQ (Signing.Table.impl (draw keys))
            (routed <$> ((Responses honest).query (.inr k) : OracleComp (Responses honest) _))).run c =
            (fun r => (routed r,Function.update c k (some r))) <$> draw keys k := by
          rw [simulateQ_map, simulateQ_spec_query, StateT.run_map, missStep keys k c h, Functor.map_map]
        rw [outer, sample]
        dsimp only [k] at h
        simp only [forward, StateT.run, fixedBind, readSHA, pure_bind, h, sign, fixedPure,
          bind_map_left, bind_assoc, Functor.map_map]
        apply bind_congr
        intro r
        simpa only [Functor.map_map,StateT.run,routed,k,Function.comp_apply] using ih r (Function.update c k (some r)) (logs.record req.who req.physical r)
    · simp only [forward,model,StateT.run_lift,fixedBind,readSHA,simulateQ_pure,StateT.run_pure,pure_bind,StateT.run]
      exact ih (sha m) c logs

/-- The cache and all by-key physical histories survive presampling. The
distributions used to fill the signing table are independent of SHA and the
wallet's private random tape at each fixed digest address. -/
theorem compiled_fixedTable (sha : ByteArray → BindingDigest) (keys : Fin honest → EnrollmentSecret)
    (P : OracleComp (Requests honest) A) (c : Cache honest) (logs : Logs honest) :
    ∃ addresses : List (Key honest),
      (Signing.Table.prefill (draw keys) addresses c >>= fun table =>
        simulateQ (Signing.Table.fixed (fun k => (table k).getD none)) (analytical sha P c logs)) =ᵈ
      simulateQ (Signing.Table.fixed sha) (run keys (compiled P c) logs) := by
  obtain ⟨addresses,bound⟩ := Signing.Table.finiteKeys (analytical sha P c logs)
  refine ⟨addresses, ?_⟩
  rw [compiled_fixed]
  exact Signing.Table.fixedTableFrom _ _ _ none _ bound

/-- The same finite set of digest addresses suffices for every member of an
arbitrary finite family of SHA worlds and adaptive request programs. The
prefill distribution, including its initial cache, is outside that choice. -/
theorem compiled_fixedFamily {W : Type} [Finite W] (sha : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : W → OracleComp (Requests honest) A)
    (c : Cache honest) (logs : W → Logs honest) :
    ∃ addresses : List (Key honest), ∀ w,
      (Signing.Table.prefill (draw keys) addresses c >>= fun table =>
        simulateQ (Signing.Table.fixed (fun k => (table k).getD none)) (analytical (sha w) (P w) c (logs w))) =ᵈ
      simulateQ (Signing.Table.fixed (sha w)) (run keys (compiled (P w) c) (logs w)) := by
  classical
  let _ := Fintype.ofFinite W
  choose per covers using fun w => Signing.Table.finiteKeys (analytical (sha w) (P w) c (logs w))
  let addresses := (Finset.univ : Finset W).toList.flatMap per
  refine ⟨addresses,fun w => ?_⟩
  rw [compiled_fixed]
  apply Signing.Table.fixedTableFrom
  apply IsQueryBoundP.of_imp _ (covers w)
  rintro (n | k) h
  · exact h
  · simp only [Signing.Table.outside, decide_eq_true_eq] at h ⊢
    intro mem
    exact h (List.mem_flatMap.mpr ⟨w, by simp, mem⟩)

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
