-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrefixCharge
import Socket.Proofs.Priv.Perfect
import Socket.Proofs.ZK.Entry

/-! A private draw before the three lookups leaves the current table unchanged.
The identity below includes the verifier's replies on the resulting live table. -/

namespace DeviceBinding.SharpDate.Bridge

open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)

section
variable {T : Type} (draw : ProbComp T) (f : T → Replay.Prover)

noncomputable def sample : Replay.Prover := do
  let t ← (liftM draw : OracleComp (ProverSpec Address FieldWord) T)
  f t

theorem sample_calls (bound : ∀ t, IsQueryBoundP (f t) (fun u => u.isRight = true) 3) :
    IsQueryBoundP (sample draw f) (fun u => u.isRight = true) 3 := by
  have drawn : IsQueryBoundP (liftComp draw (ProverSpec Address FieldWord))
      (fun u => u.isRight = true) 0 :=
    (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
      (isQueryBoundP_liftComp_zero (H := Address) (Chal := FieldWord) draw)
  exact isQueryBoundP_bind drawn (fun t _ => bound t)

theorem sample_charges (bound : ∀ t, IsQueryBoundP (f t) (fun u => u.isRight = true) 3) :
    IsQueryBoundP (Replay.augmented p d n hash (sample draw f))
      (fun u => u.isRight = true) 6 :=
  (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
    (Replay.calls p d n hash (sample draw f) 3 (sample_calls draw f bound))

end

variable [DecidableEq Address] (start : Honest.Table)
  {T : Type} (draw : ProbComp T) (f : T → Replay.Prover)

theorem sample_original :
    Replay.original p d n hash start (sample draw f) =
      (draw >>= fun t => Replay.original p d n hash start (f t)) := by
  have eq : sample draw f = (liftComp draw (ProverSpec Address FieldWord) >>= f) := rfl
  have lifted : (simulateQ roImpl (liftComp draw (ProverSpec Address FieldWord))).run start =
      (fun t => (t,start)) <$> draw := roImpl_liftComp draw start
  simp only [Replay.original, Decoration.original, eq, simulateQ_bind, StateT.run_bind,
    lifted, bind_map_left, bind_assoc]

end DeviceBinding.SharpDate.Bridge
