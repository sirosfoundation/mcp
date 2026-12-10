-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousProducerPorts

namespace DeviceBinding.AnonymousEnrollment.MultiUser
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon
open Signing.ReplayAuxiliary (embed)

variable {A B : Type}

/-- The two state handlers of the frozen mixed-public execution with both final
caches retained. This exposes their order for comparing the local SHAKE table. -/
noncomputable def stageSHA : QueryImpl MixedPublicReads (StateT Cache (OracleComp ShakeProjection.RawShake))
  | .inl q => fun c => liftComp ((Signing.Table.impl (fun _ => $ᵗ BindingDigest) q).run c) ShakeProjection.RawShake
  | .inr msg => StateT.lift (ShakeProjection.RawShake.query (.inr msg))

noncomputable def evalMixed (P : OracleComp MixedPublicReads A) (sha : Cache) (shake : LocalShakeCache) :
    ProbComp ((A × Cache) × LocalShakeCache) :=
  (simulateQ (Signing.Table.impl (fun _ => $ᵗ Prefix128)) ((simulateQ stageSHA P).run sha)).run shake

theorem frozenMixed_projection (P : OracleComp MixedPublicReads A) (sha : Cache) :
    runMixedPublic P sha = (fun z => z.1.1) <$> evalMixed P sha (fun _ => none) := by
  change Prod.fst <$> (simulateQ (Signing.Table.impl (fun _ => $ᵗ Prefix128))
    (Prod.fst <$> (simulateQ stageSHA P).run sha)).run (fun _ => none) = _
  simp only [evalMixed, simulateQ_map, StateT.run_map, Functor.map_map]

theorem evalMixed_bind (P : OracleComp MixedPublicReads A) (next : A → OracleComp MixedPublicReads B)
    (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (P >>= next) sha shake = (evalMixed P sha shake >>= fun z => evalMixed (next z.1.1) z.1.2 z.2) := by
  simp only [evalMixed, simulateQ_bind, StateT.run_bind]

theorem evalMixed_map (f : A → B) (P : OracleComp MixedPublicReads A) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (f <$> P) sha shake = (fun z => ((f z.1.1,z.1.2),z.2)) <$> evalMixed P sha shake := by
  simp only [evalMixed, simulateQ_map, StateT.run_map]

theorem rawRun_bind (P : OracleComp Raw A) (next : A → OracleComp Raw B) (sha : Cache) :
    runPublic (P >>= next) sha = (runPublic P sha >>= fun z => runPublic (next z.1) z.2) := by
  simp only [runPublic, simulateQ_bind, StateT.run_bind]

theorem rawRun_map (f : A → B) (P : OracleComp Raw A) (sha : Cache) :
    runPublic (f <$> P) sha = (fun z => (f z.1,z.2)) <$> runPublic P sha := by
  simp only [runPublic, simulateQ_map, StateT.run_map]

theorem rawRun_coins (P : ProbComp A) (sha : Cache) :
    runPublic (liftComp P Raw) sha = (fun a => (a,sha)) <$> P := by
  unfold runPublic
  rw [liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [liftComp_query]
  change (simulateQ (Signing.Table.impl (fun _ => $ᵗ BindingDigest))
    (Raw.query (.inl t) : OracleComp Raw (unifSpec.Range t))).run st = _
  rw [simulateQ_spec_query]
  rfl

private theorem shakeCoins (P : ProbComp A) (shake : LocalShakeCache) :
    (simulateQ (Signing.Table.impl (K := ByteArray) (fun _ => $ᵗ Prefix128))
      (liftComp P ShakeProjection.RawShake)).run shake = (fun a => (a,shake)) <$> P := by
  rw [liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [liftComp_query]
  change (simulateQ (Signing.Table.impl (K := ByteArray) (fun _ => $ᵗ Prefix128))
    (ShakeProjection.RawShake.query (.inl t) : OracleComp ShakeProjection.RawShake (unifSpec.Range t))).run st = _
  rw [simulateQ_spec_query]
  rfl

private theorem evalMixed_rawQuery (q : Raw.Domain) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (MixedPublicReads.query (.inl q)) sha shake =
      (fun z => (z,shake)) <$> (Signing.Table.impl (fun _ => $ᵗ BindingDigest) q).run sha := by
  simp only [evalMixed, simulateQ_spec_query, stageSHA]
  exact shakeCoins _ shake

theorem evalMixed_raw (P : OracleComp Raw A) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (embed P) sha shake = (fun z => (z,shake)) <$> runPublic P sha := by
  induction P using OracleComp.inductionOn generalizing sha with
  | pure a => rfl
  | query_bind q cont ih =>
    have port : embed (Aux := ShakePort) ((Raw.query q : OracleComp Raw _) >>= cont) =
        ((MixedPublicReads.query (.inl q) : OracleComp MixedPublicReads _) >>= fun a => embed (cont a)) := by
      simp only [embed, simulateQ_bind, simulateQ_spec_query]
      rfl
    rw [port, evalMixed_bind, evalMixed_rawQuery, bind_map_left, rawRun_bind, map_bind]
    rw [show runPublic (Raw.query q) sha = (Signing.Table.impl (fun _ => $ᵗ BindingDigest) q).run sha by
      simp only [runPublic, simulateQ_spec_query]]
    exact bind_congr fun (z : Raw.Range q × Cache) => ih z.1 z.2

theorem evalMixed_shake (key : ByteArray) (sha : Cache) (shake : LocalShakeCache) :
    evalMixed (MixedPublicReads.query (.inr key)) sha shake = ((fun z => ((z.1,sha),z.2)) <$>
      (Signing.Table.impl (fun _ => $ᵗ Prefix128) (.inr key)).run shake) := by
  simp only [evalMixed, simulateQ_spec_query, stageSHA, StateT.run_lift, bind_pure_comp, simulateQ_map, StateT.run_map]
  rfl

end DeviceBinding.AnonymousEnrollment.MultiUser
