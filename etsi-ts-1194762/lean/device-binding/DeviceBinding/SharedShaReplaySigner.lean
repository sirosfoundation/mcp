-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharedShaReplay

namespace DeviceBinding.SharedShaReplay

open OracleComp OracleSpec SharedShaXmd

private local instance : Module P256Scalar P256Point := p256ScalarModule p256_order_annihilates

theorem lowerRaw_embed {A : Type} (P : OracleComp Raw A) :
    lowerRaw (Signing.ReplayAuxiliary.embed (Aux := ScalarPort) P) = P := by
  induction P using OracleComp.inductionOn with
  | pure _ => rfl
  | query_bind t next ih =>
    simp only [lowerRaw, Signing.ReplayAuxiliary.embed, simulateQ_bind, simulateQ_spec_query] at ih ⊢
    exact bind_congr ih

private theorem runPublic_lift {A : Type} (P : ProbComp A) (table : Cache) :
    runPublic (liftComp P Raw) table = (fun a => (a, table)) <$> P := by
  unfold runPublic
  rw [OracleComp.liftComp_eq_liftM]
  apply QueryImpl.Stateful.simulateQ_liftComp_run_of_query
  intro t st
  rw [OracleComp.liftComp_query]
  change (simulateQ (Signing.Table.impl (fun _ => $ᵗ BindingDigest))
    (liftM (Raw.query (.inl t)) : OracleComp Raw (unifSpec.Range t))).run st = _
  rw [simulateQ_spec_query]
  simp [Signing.Table.impl, StateT.run_lift]

/-- A forwarded signature uses the digest from the actual raw-table lookup
before drawing fresh randomized ECDSA coins. Its original message and reply
are passed to the existing chronological log operation. -/
theorem runClient_sign (secret : P256Scalar) (shake : ByteArray → Prefix128) (msg : ByteArray)
    (log : SigningLog) (table : Cache) : runClient secret shake (sign msg) log table = (do
      let (digest, table) ← runPublic (raw msg) table
      let reply ← Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative digest)
      pure ((reply, (Signing.advanceLog (0, log) msg reply).2), table)) := by
  unfold runClient
  rw [compile_sign]
  change runPublic (lowerRaw (Signing.ReplayAuxiliary.embed (Aux := ScalarPort) (do
    let digest ← raw msg
    let reply ← liftComp (Signing.randomizedSign p256XModOrder p256Generator secret
      (InnerDigestSigning.p256Representative digest)) Raw
    pure (reply, (Signing.advanceLog (0, log) msg reply).2)))) table = _
  rw [lowerRaw_embed]
  have bindRaw {A B : Type} (p : OracleComp Raw A) (f : A → OracleComp Raw B) (c : Cache) :
      runPublic (p >>= f) c = (runPublic p c >>= fun z => runPublic (f z.1) z.2) := by
    simp only [runPublic, simulateQ_bind, StateT.run_bind]
  rw [bindRaw]
  apply bind_congr
  rintro ⟨digest, table⟩
  rw [bindRaw, runPublic_lift, bind_map_left]
  rfl

/-- A prior raw query, binding computation, or XMD block can have filled the
same byte address. The physical signature then uses that exact cached word. -/
theorem runClient_sign_cached (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (msg : ByteArray) (log : SigningLog) (table : Cache) (digest : BindingDigest)
    (hit : table msg = some digest) :
    runClient secret shake (sign msg) log table =
      (fun reply => ((reply, (Signing.advanceLog (0, log) msg reply).2), table)) <$>
        Signing.randomizedSign p256XModOrder p256Generator secret (InnerDigestSigning.p256Representative digest) := by
  rw [runClient_sign]
  have hr : runPublic (raw msg) table = pure (digest, table) := by
    simp only [runPublic, raw, simulateQ_spec_query, Signing.Table.impl, StateT.run, hit]
  rw [hr, pure_bind]
  exact (map_eq_bind_pure_comp _ _ _).symm

end DeviceBinding.SharedShaReplay
