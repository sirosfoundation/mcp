-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerCoupling
import DeviceBinding.AnonymousProducerSigningCost

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec ENNReal SharedShaXmd SharedShaReplay Socket CanonicalFourSlot AcceptedTranscript
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (embed)

variable {honest : Nat} {A B : Type}

private theorem native_map (keys : Fin honest → EnrollmentSecret) (f : A → B) (P : OracleComp (Ports honest) A)
    (logs : Logs honest) : run keys (f <$> P) logs = (fun z => (f z.1,z.2)) <$> run keys P logs := by
  simp only [run, simulateQ_map, StateT.run_map]

/-- A final raw SHA computation sees the very same table used by the producer,
including when it depends on every physical log and the returned sibling. -/
theorem clientProgram_resume (keys : Fin honest → EnrollmentSecret) (P : OracleComp (WalletClient honest) A)
    (logs : Logs honest) (next : A × Logs honest → OracleComp Raw B) (sha : Cache) :
    runMixedPublic (runWallet keys P logs >>= fun z => embed (next z)) sha =
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (run keys (clientProgram P) logs >>= next) sha := by
  rw [frozenMixed_projection, evalMixed_bind, localRun_coupling, bind_map_left, map_bind]
  simp only [clientProgram, native_map, Signing.Table.run, runPublic, simulateQ_bind, StateT.run_bind,
    bind_map_left, map_bind, evalMixed_raw, Functor.map_map]

private theorem mixedCoins_embed (P : ProbComp A) :
    liftComp P MixedPublicReads = embed (liftComp P Raw) := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind q cont ih =>
    rw [liftComp_bind, liftComp_bind, liftComp_query, liftComp_query]
    simp only [embed, simulateQ_bind] at ih ⊢
    exact bind_congr ih

theorem frozenSample_bind (P : ProbComp A) (next : A → OracleComp MixedPublicReads B) (sha : Cache) :
    runMixedPublic ((liftComp P MixedPublicReads) >>= next) sha = (P >>= fun a => runMixedPublic (next a) sha) := by
  rw [frozenMixed_projection, evalMixed_bind, mixedCoins_embed, evalMixed_raw, rawRun_coins,
    Functor.map_map, bind_map_left, map_bind]
  exact bind_congr fun a => (frozenMixed_projection (next a) sha).symm

theorem nativeSample_bind (P : ProbComp A) (next : A → OracleComp Raw B) (sha : Cache) :
    Signing.Table.run (fun _ => $ᵗ BindingDigest) ((liftComp P Raw) >>= next) sha =
      (P >>= fun a => Signing.Table.run (fun _ => $ᵗ BindingDigest) (next a) sha) := by
  change Prod.fst <$> runPublic ((liftComp P Raw) >>= next) sha = _
  rw [rawRun_bind, rawRun_coins, bind_map_left, map_bind]
  rfl

variable {L limbs coreCount : Nat} {G1 Tom Out : Type} {cfg : TransferConfig} {profile : Profile}
variable [AddCommGroup G1] [Module BLSScalar G1] {I : Issuer BLSScalar G1 L}
variable (pg : PedGens G1) (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg) (valid : cfg.Valid)
local notation "Pair" => PhysicalPair G1 Out L limbs cfg.reps

private noncomputable def finalScan (pub : Fin honest → PublicKey) (z : Option Pair × Logs honest) :
    OracleComp Raw Bool := do
  match z.1 with
  | none => pure false
  | some pair =>
    let digest ← raw pair.accepted.view.target.message
    pure (decide (pair.accepted.digest = digest) &&
      (physicalForgery (profile := profile) pg v valid pub pair.accepted pair.original pair.sibling z.2).isSome)

/-- Score the returned pair and every physical signing log in the frozen
mixed experiment; the final digest comes from its original cache. -/
noncomputable def frozenScan (P : (Fin honest → PublicKey) → OracleComp (WalletClient honest) (Option Pair)) :
    OracleComp MixedPublicReads Bool := do
  let keys ← liftComp (sampleHonestKeys honest) MixedPublicReads
  let pub := honestPublicKey ∘ keys
  let z ← runWallet keys (P pub) (fun _ => [])
  embed (finalScan (profile := profile) pg v valid pub z)

/-- The frozen physical signing and two real mixed tables give exactly the
native multi-user direct scan, with the original and replay observations
produced once by the given wallet computation. -/
theorem frozenScan_eq (P : (Fin honest → PublicKey) → OracleComp (WalletClient honest) (Option Pair)) :
    runMixedPublic (frozenScan (profile := profile) pg v valid P) (fun _ => none) =
      Signing.Table.run (fun _ => $ᵗ BindingDigest)
        (scanProgram (profile := profile) pg v valid (fun pub => clientProgram (P pub))) (fun _ => none) := by
  unfold frozenScan scanProgram
  rw [frozenSample_bind, nativeSample_bind]
  apply bind_congr
  intro keys
  exact clientProgram_resume keys _ _ (finalScan (profile := profile) pg v valid _) _

theorem frozenScan_probability_eq_advantage
    (P : (Fin honest → PublicKey) → OracleComp (WalletClient honest) (Option Pair)) :
    Pr{let won ← runMixedPublic (frozenScan (profile := profile) pg v valid P) (fun _ => none)}[won = true] =
      advantage (scanClient (profile := profile) pg v valid (fun pub => clientProgram (P pub))) := by
  rw [frozenScan_eq]
  exact physicalScan_probability_eq_advantage pg v valid _

end DeviceBinding.AnonymousEnrollment.MultiUser
