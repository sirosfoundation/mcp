-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.ServiceReportBound

/-! A public continuation may spend one further ordinary signing call. The actual challenger keeps its row in the successful ledger. -/

namespace Socket.Credential.Pair.Service.Supplement
open Star OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Issuance
variable {F A B D W O : Type} {L : ℕ} {I : Scheme F L}
theorem lift_law (J : FreshSigner I A B D) (k : I.Key) {α : Type} (oa : ProbComp α)
    (s : List (Fin L → F)) :
    (simulateQ (J.online k) (liftComp oa (unifSpec + Send F A B L))).run s =
      (fun a => (a, s)) <$> oa := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure x => simp
  | query_bind t f ih =>
    simp only [liftComp_bind, simulateQ_bind, StateT.run_bind]
    have hq : (simulateQ (J.online k) (liftComp (liftM (unifSpec.query t) : ProbComp _)
        (unifSpec + Send F A B L))).run s = (fun a => (a, s)) <$> liftM (unifSpec.query t) := by
      simp only [liftComp_query]
      change (simulateQ (J.online k)
        (liftM ((unifSpec + Send F A B L).query (.inl t)))).run s = _
      rw [simulateQ_spec_query]
      simp [FreshSigner.online]
    rw [hq, bind_map_left, map_bind]
    exact bind_congr fun a => ih a s


variable (J : FreshSigner I A B D)
    (pre : I.Public → OracleComp (unifSpec + Send F A B L) W)
    (draw : ProbComp (Fin L → F))
    (use : I.Public → W → (Fin L → F) → Option (A × B) → ProbComp O)
local notation "Spec" => unifSpec + Send F A B L

def client (pk : I.Public) : OracleComp (Spec) O := do
  let st ← pre pk
  let m ← liftComp draw (Spec)
  let r ← liftM ((Spec).query (.inr m))
  liftComp (use pk st m r) (Spec)

theorem calls (s : ℕ) (hs : ∀ pk, IsQueryBoundP (pre pk) (fun u => u.isRight = true) s)
    (pk : I.Public) :
    IsQueryBoundP (client pre draw use pk) (fun u => u.isRight = true) (s+1) := by
  refine isQueryBoundP_bind (n := s) (m := 1) (hs pk) ?_
  intro st _
  refine isQueryBoundP_bind (n := 0) (m := 1) (coin_free _ ) ?_
  intro m _
  refine isQueryBoundP_bind (n := 1) (m := 0)
    ((isQueryBoundP_query_iff _ _ 1).mpr (fun _ => Nat.one_pos)) ?_
  exact fun _ _ => coin_free _

def complete (z : I.Key × W × List (Fin L → F)) :
    ProbComp (I.Key × O × List (Fin L → F)) := do
  let m ← draw
  let d ← J.draw z.1
  let r := J.returns z.1 d m
  (fun w => (z.1,w,Machine.record m r z.2.2)) <$> use (I.pk z.1) z.2.1 m r

theorem law :
    onlineTrial J (client pre draw use) = (onlineTrial J pre >>= complete J draw use) := by
  unfold onlineTrial
  rw [bind_assoc]
  refine bind_congr fun k => ?_
  simp only [client,simulateQ_bind,StateT.run_bind,map_bind,bind_map_left]
  refine bind_congr fun ⟨st,log⟩ => ?_
  simp only [lift_law,bind_map_left,simulateQ_spec_query,complete]
  refine bind_congr fun m => ?_
  simp only [FreshSigner.online, StateT.run,bind_assoc,pure_bind,Functor.map_map]

end Socket.Credential.Pair.Service.Supplement
