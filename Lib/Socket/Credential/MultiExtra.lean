-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.MultiSuffix
import Socket.Credential.AdditionalCall

/-! One initial online query followed by a variable-length public client. The private ledger starts with exactly that query's successful row. -/
namespace Socket.Credential.MultiUser.Tree
open Socket.Credential Star Socket OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192


open Pair.Service.Supplement Issuance Pair
variable {F A B D W : Type} {L : ℕ} {I : Scheme F L}
variable (draw : ProbComp (Fin L → F)) (afterDraw : (Fin L → F) → Option (A × B) → OracleComp (unifSpec + Issuance.Send F A B L) W)
def extra : OracleComp (unifSpec + Issuance.Send F A B L) W := do
  let m ← liftComp draw (unifSpec + Issuance.Send F A B L)
  let r ← liftM (((unifSpec + Issuance.Send F A B L)).query (.inr m))
  afterDraw m r

theorem extra_calls (s : ℕ) (h : ∀ m r, IsQueryBoundP (afterDraw m r) (fun u => u.isRight = true) s) :
    IsQueryBoundP (extra draw afterDraw) (fun u => u.isRight = true) (s+1) := by
  unfold extra
  refine (isQueryBoundP_bind (n := 0) (m := s+1) (coin_free _) ?_).mono (by omega)
  intro m _
  rw [isQueryBoundP_query_bind_iff]
  exact ⟨Or.inr (by omega),fun r => (h m r).mono (by split <;> omega)⟩

variable (J : FreshSigner I A B D) (key : I.Key)
noncomputable def answer (m : Fin L → F) (r : Option (A × B)) :=
  (simulateQ (J.online key) (afterDraw m r)).run []

theorem extra_law (h : ∀ m r t,
    (simulateQ (J.online key) (afterDraw m r)).run t =
      (fun z => (z.1,z.2 ++ t)) <$> answer afterDraw J key m r) :
    (fun z => (key,z)) <$> (simulateQ (J.online key) (extra draw afterDraw)).run [] = (do
      let m ← draw
      let d ← J.draw key
      let r := J.returns key d m
      (fun w : W × List (Fin L → F) => (key,w.1,w.2 ++ Machine.record m r [])) <$> answer afterDraw J key m r) := by
  simp only [extra,simulateQ_bind,StateT.run_bind,map_bind,privateCoins,bind_map_left]
  refine bind_congr fun m => ?_
  simp only [simulateQ_spec_query,FreshSigner.online, StateT.run,bind_assoc,pure_bind]
  refine bind_congr fun d => ?_
  have E := h m (J.returns key d m) (Machine.record m (J.returns key d m) [])
  unfold StateT.run at E
  rw [E,Functor.map_map]
end Socket.Credential.MultiUser.Tree
