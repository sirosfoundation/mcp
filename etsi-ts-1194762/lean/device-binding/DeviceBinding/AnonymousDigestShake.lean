-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousDigestWalletTape
import DeviceBinding.AnonymousDigestSigningResolved

namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay Rewinding
open SharedShaReplay.AuxiliaryCommon

set_option linter.unusedSimpArgs false

variable {honest : Nat} {A : Type}

theorem addressRun_resolved (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (route : ByteArray → ByteArray) (P : OracleComp (Ports honest) A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    simulateQ (resolved sha tab) (addressRun route P st) = (simulateQ (signed (sha ∘ route) tab) P).run st := by
  induction P using OracleComp.inductionOn generalizing st with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [addressRun,simulateQ_bind,simulateQ_spec_query,StateT.run_bind] at ih ⊢
    rcases q with (n | ⟨i,m⟩) | m
    · simp [addressStep,signed,StateT.run_lift,resolved,ih]
    · simp [addressStep,signed,StateT.run,resolved,Request.key]
      exact ih _ _
    · have ask : (addressStep route (.inr m)).run st = (fun r => (r,st)) <$>
          ((Requests honest).query (.inr (route m)) : OracleComp (Requests honest) _) := by simp [addressStep,StateT.run_lift]
      rw [ask]
      simp only [simulateQ_map,simulateQ_spec_query,resolved,map_pure,pure_bind,signed,StateT.run]
      exact ih _ _

/-- At fixed SHA and digest-indexed signature replies, only the private wallet
coins and the independent public SHAKE port remain open. -/
def openShake (sha : ByteArray → BindingDigest) (tab : Key honest → Reply) :
    QueryImpl (WalletClient honest) (StateT (Signing.PassLog P256Scalar (SignRequest honest)) (OracleComp ShakeProjection.RawShake))
  | .inl (.inl n) => StateT.lift (ShakeProjection.RawShake.query (.inl n))
  | .inl (.inr (who,msg)) => fun st =>
    let r := tab (st.1,who,msg,sha msg)
    pure (r,Signing.advanceLog st (who,msg) r)
  | .inr (.inl (.inl msg)) => fun st => pure (sha msg,st)
  | .inr (.inl (.inr (dst,msg))) => fun st => pure (bbsScalarView (toFieldWord (fixedExpand sha msg dst)),st)
  | .inr (.inr msg) => StateT.lift (ShakeProjection.RawShake.query (.inr msg))

private theorem signedRaw (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (P : OracleComp Raw A) (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ (signed sha tab) (simulateQ rawNativePort P)).run st =
      (fun a => (a,st)) <$> simulateQ (Signing.Table.fixed sha) P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,map_bind]
    cases q with
    | inl n =>
      simp only [rawNativePort,simulateQ_spec_query,signed,StateT.run_lift,Signing.Table.fixed,bind_assoc,pure_bind]
      exact bind_congr ih
    | inr m =>
      simp only [rawNativePort,simulateQ_spec_query,signed,StateT.run,Signing.Table.fixed,pure_bind]
      exact ih _

private theorem signedCoins (sha : ByteArray → BindingDigest) (tab : Key honest → Reply) (P : ProbComp A)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ (signed sha tab) (liftComp P (Ports honest))).run st = (fun r => (r,st)) <$> P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind,liftComp_query,simulateQ_bind,StateT.run_bind,map_bind]
    change (signed sha tab (.inl (.inl q))).run st >>= _ = _
    simp only [signed,StateT.run_lift,bind_assoc,pure_bind]
    exact bind_congr ih

/-- Running the real lazy SHAKE sampler outside the wallet's private tape is
exactly the usual SHAKE table handler. Both complete caches are visible in
this joint statement through the supplied wallet result and the final state. -/
theorem localRun_openShake (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (P : OracleComp (WalletClient honest) A) (shake : LocalShakeCache)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    (simulateQ (signed sha tab) (localRun P shake)).run st =
      (fun z => ((z.1.1,z.2),z.1.2)) <$>
        (simulateQ (Signing.Table.impl (fun _ => $ᵗ Prefix128)) ((simulateQ (openShake sha tab) P).run st)).run shake := by
  induction P using OracleComp.inductionOn generalizing shake st with
  | pure _ => rfl
  | query_bind q cont ih =>
    simp only [localRun,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,map_bind] at ih ⊢
    rcases q with (n | ⟨i,m⟩) | ((m | ⟨dst,m⟩) | m)
    · simp only [localStep,StateT.run_lift,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,signed,
        openShake,Signing.Table.impl,simulateQ_pure,StateT.run_pure,bind_assoc,pure_bind,map_bind]
      exact bind_congr fun r => ih r shake st
    · simp only [localStep,StateT.run_lift,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,signed,
        openShake,simulateQ_pure,StateT.run_pure,StateT.run,pure_bind]
      exact ih _ _ _
    · simp only [localStep,StateT.run_lift,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,signed,
        openShake,simulateQ_pure,StateT.run_pure,StateT.run,pure_bind]
      exact ih _ _ _
    · simp only [localStep,StateT.run_lift,simulateQ_bind,StateT.run_bind,signedRaw,simulateQ_map,
        nativeExpand_fixed,map_pure,openShake,simulateQ_pure,StateT.run_pure,StateT.run,pure_bind]
      exact ih _ _ _
    · have ask : (openShake sha tab (.inr (.inr m))).run st = (fun r => (r,st)) <$>
            (ShakeProjection.RawShake.query (.inr m) : OracleComp ShakeProjection.RawShake _) := by
          simp [openShake,StateT.run_lift]
      rw [ask,simulateQ_map,simulateQ_spec_query,StateT.run_map]
      cases h : shake m with
      | some r =>
        have physical : (Signing.Table.impl (K := ByteArray) (fun _ => $ᵗ Prefix128) (.inr m)).run shake =
            pure (r,shake) := by simp only [Signing.Table.impl,StateT.run,h]
        have hit : (localStep (honest := honest) (.inr (.inr m))).run shake = pure (r,shake) := by simp [localStep,StateT.run,h]
        rw [physical,hit,simulateQ_pure,StateT.run_pure,map_pure,pure_bind,pure_bind]
        exact ih r shake st
      | none =>
        have physical : (Signing.Table.impl (K := ByteArray) (fun _ => $ᵗ Prefix128) (.inr m)).run shake =
            (fun r => (r,Function.update shake m (some r))) <$> ($ᵗ Prefix128) := by
          simp only [Signing.Table.impl,StateT.run,h]
          rfl
        have miss : (localStep (honest := honest) (.inr (.inr m))).run shake =
            (fun r => (r,Function.update shake m (some r))) <$> liftComp ($ᵗ Prefix128) (Ports honest) := by
          simp only [localStep,StateT.run,h,map_eq_bind_pure_comp]
          rfl
        rw [physical,miss,simulateQ_map,StateT.run_map,signedCoins]
        simp only [bind_map_left,Functor.map_map]
        exact bind_congr fun r => ih r (Function.update shake m (some r)) st

noncomputable def openPass (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A) (world : fixedTape.World) :
    OracleComp ShakeProjection.RawShake ((A × WalletLog honest) × fixedTape.World) :=
  (fun z => ((z.1.1,z.2.2),z.1.2)) <$>
    (simulateQ (openShake (sha ∘ route) tab) (walletTape P world)).run (0,[])

theorem walletPass_open (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (route : ByteArray → ByteArray) (P : OracleComp (WalletClient honest) A)
    (world : fixedTape.World) (shake : LocalShakeCache) :
    simulateQ (resolved sha tab) (walletPass route P world shake) =
      (fun z => (z.1.1,z.1.2,z.2)) <$> (simulateQ (Signing.Table.impl (fun _ => $ᵗ Prefix128))
        (openPass sha tab route P world)).run shake := by
  simp only [walletPass,openPass,simulateQ_map,addressRun_resolved,localRun_openShake,StateT.run_map,Functor.map_map]

noncomputable def openCollect (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (choose : Nat → List (A × WalletLog honest) → (ByteArray → ByteArray) × OracleComp (WalletClient honest) A) :
    Nat → Nat → List (A × WalletLog honest) → fixedTape.World →
      OracleComp ShakeProjection.RawShake (List (A × WalletLog honest) × fixedTape.World)
  | 0, _, prev, world => pure (prev,world)
  | t+1, j, prev, world => do
    let (route,P) := choose j prev
    let (out,world') ← openPass sha tab route P world
    openCollect sha tab choose t (j+1) (out :: prev) world'

/-- The SHAKE table in the entire adaptive sequence is the standard lazy
public-table handler on the recorded raw addresses, with all earlier setup
entries retained. Every pass uses its own SHA route and the common response
table, and all final wallet observations and caches are preserved jointly. -/
theorem walletCollect_open (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (choose : Nat → List (A × WalletLog honest) → (ByteArray → ByteArray) × OracleComp (WalletClient honest) A)
    (T j : Nat) (prev : List (A × WalletLog honest)) (world : fixedTape.World) (shake : LocalShakeCache) :
    simulateQ (resolved sha tab) (walletCollect choose T j prev world shake) =
      (fun z => (z.1.1,z.1.2,z.2)) <$> (simulateQ (Signing.Table.impl (fun _ => $ᵗ Prefix128))
        (openCollect sha tab choose T j prev world)).run shake := by
  induction T generalizing j prev world shake with
  | zero => rfl
  | succ t ih =>
    simp only [walletCollect,openCollect,simulateQ_bind,StateT.run_bind,map_bind,walletPass_open,bind_map_left]
    apply bind_congr
    rintro ⟨⟨out,nextWorld⟩,nextShake⟩
    exact ih _ _ _ _

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
