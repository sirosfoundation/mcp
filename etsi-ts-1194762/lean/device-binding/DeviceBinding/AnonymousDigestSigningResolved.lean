-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestSigningPass

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon

variable {honest : Nat} {A : Type}

def resolved (sha : ByteArray → BindingDigest) (table : Key honest → Reply) :
    QueryImpl (Requests honest) ProbComp
  | .inl (.inl n) => unifSpec.query n
  | .inl (.inr req) => pure (table (req.key (sha req.physical)))
  | .inr msg => pure (sha msg)

def Agrees (c : Cache honest) (table : Key honest → Reply) : Prop :=
  ∀ k v, c k = some v → table k = v

private theorem agrees_set (c : Cache honest) (tab : Key honest → Reply) (consistent : Agrees c tab)
    (k : Key honest) : Agrees (Function.update c k (some (tab k))) tab := by
  intro j v hit
  by_cases same : j = k
  · subst j
    simpa using hit
  · rw [Function.update_of_ne same] at hit
    exact consistent j v hit

/-- After fixing a consistent response table, forgetting the physical cache
and signing history yields the same program evaluated against that one table
at the digest of each actual physical address. This is valid for one composed
adaptive schedule, with outputs of all constituent passes still retained. -/
theorem analytical_projection (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (P : OracleComp (Requests honest) A) (c : Cache honest) (logs : Logs honest) (consistent : Agrees c tab) :
    (fun z => z.1.1) <$> simulateQ (Signing.Table.fixed tab) (analytical sha P c logs) =
      simulateQ (resolved sha tab) P := by
  induction P using OracleComp.inductionOn generalizing c logs with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [analytical, simulateQ_map, Functor.map_map, simulateQ_bind, simulateQ_spec_query,
      StateT.run_bind, map_bind] at ih ⊢
    rcases q with (n | req) | m
    · simp only [model, resolved, StateT.run_lift, simulateQ_bind, simulateQ_spec_query,
        Signing.Table.fixed, bind_assoc, simulateQ_pure, pure_bind]
      exact bind_congr fun r => ih r c logs consistent
    · let k := req.key (sha req.physical)
      cases h : c k with
      | some r =>
        have same := consistent k r h
        dsimp only [k] at h same
        simp only [model,StateT.run,h,simulateQ_pure,resolved,pure_bind,same]
        exact ih r c logs consistent
      | none =>
        dsimp only [k] at h
        simp only [model,StateT.run,h,simulateQ_bind,simulateQ_spec_query,Signing.Table.fixed,pure_bind,
          simulateQ_pure,resolved]
        exact ih (tab k) _ _ (agrees_set c tab consistent k)
    · simp only [model,StateT.run,simulateQ_pure,resolved,pure_bind]
      exact ih (sha m) c logs consistent

def signed (virtual : ByteArray → BindingDigest) (tab : Key honest → Reply) :
    QueryImpl (Ports honest) (StateT (Signing.PassLog P256Scalar (SignRequest honest)) ProbComp)
  | .inl (.inl n) => StateT.lift (liftM (unifSpec.query n))
  | .inl (.inr (who,msg)) => fun st =>
    let r := tab (st.1,who,msg,virtual msg)
    pure (r,Signing.advanceLog st (who,msg) r)
  | .inr msg => fun st => pure (virtual msg,st)

def signedPass (virtual : ByteArray → BindingDigest) (tab : Key honest → Reply) (P : OracleComp (Ports honest) A) :
    ProbComp (A × WalletLog honest) :=
  (fun z => (z.1,z.2.2)) <$> (simulateQ (signed virtual tab) P).run (0,[])

private theorem ownCoin_resolve (sha : ByteArray → BindingDigest) (tab : Key honest → Reply) (P : ProbComp A) :
    simulateQ (resolved sha tab) (simulateQ ownCoin P) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind n cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,ownCoin,resolved]
    exact bind_congr ih

set_option linter.unusedSimpArgs false in
private theorem resolvedStep (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A) (st : PassState honest) :
    simulateQ (resolved sha tab) ((simulateQ (passStep route) P).run st) =
      (fun z => (z.1.1,z.2,z.1.2)) <$>
        (simulateQ fixedTape.answer ((simulateQ (signed (sha ∘ route) tab) P).run st.2)).run st.1 := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,map_bind] at ih ⊢
    rcases q with (n | ⟨i,m⟩) | m
    · have coin : ((signed (sha ∘ route) tab (.inl (.inl n))).run st.2) =
          (fun r => (r,st.2)) <$> (liftM (unifSpec.query n) : ProbComp _) := by
          simp [signed,StateT.run_lift]
      rw [coin]
      simp only [passStep,StateT.run,simulateQ_map,ownCoin_resolve,bind_map_left,
        simulateQ_spec_query,StateT.run_map,map_bind]
      have tapeMap : ((fun r => (r,st.2)) <$> fixedTape.answer n) st.1 =
          (fun z => ((z.1,st.2),z.2)) <$> (fixedTape.answer n).run st.1 := by
        exact StateT.run_map _ _ _
      rw [tapeMap, bind_map_left]
      apply bind_congr
      intro z
      exact ih z.1 (z.2,st.2)
    · simp only [passStep,StateT.run,simulateQ_map,simulateQ_spec_query,resolved,map_pure,pure_bind,signed,
        simulateQ_pure,StateT.run_pure]
      exact ih _ _
    · simp only [passStep,StateT.run_lift,simulateQ_bind,simulateQ_spec_query,resolved,simulateQ_pure,
        pure_bind,signed,StateT.run,StateT.run_pure]
      exact ih _ _

/-- A fixed response environment leaves only the genuine wallet coin tape
to share across passes; the signature at each ordinal uses the digest from
that pass's routed SHA view. -/
theorem pass_resolved (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A) (world : fixedTape.World) :
    simulateQ (resolved sha tab) (pass route P world) =
      (fun z => (z.1,z.2.1)) <$> (simulateQ fixedTape.answer (signedPass (sha ∘ route) tab P)).run
        (world,fixedTape.begin) := by
  simp only [pass,signedPass,simulateQ_map,resolvedStep,StateT.run_map,Functor.map_map]

/-- The uniform response-table mixture for a complete adaptive schedule at
each finite physical SHA world, keeping every pass output in the projection. -/
theorem compiled_resolvedFamily {W : Type} [Finite W] (sha : W → ByteArray → BindingDigest)
    (keys : Fin honest → EnrollmentSecret) (P : W → OracleComp (Requests honest) A)
    (logs : W → Logs honest) :
    ∃ addresses : List (Key honest), ∀ w,
      (Signing.Table.prefill (draw keys) addresses (fun _ => none) >>= fun table =>
        simulateQ (resolved (sha w) (fun k => (table k).getD none)) (P w)) =ᵈ
      ((fun z => z.1.1) <$> simulateQ (Signing.Table.fixed (sha w)) (run keys (compiled (P w) (fun _ => none)) (logs w))) := by
  obtain ⟨addresses,law⟩ := compiled_fixedFamily sha keys P (fun _ => none) logs
  refine ⟨addresses, fun w => ?_⟩
  have eq := (law w).map (fun z => z.1.1)
  simp only [map_bind] at eq
  have project (table : Cache honest) := analytical_projection (sha w) (fun k => (table k).getD none) (P w)
    (fun _ => none) (logs w) (by intro k v h; cases h)
  simpa only [project] using eq

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
