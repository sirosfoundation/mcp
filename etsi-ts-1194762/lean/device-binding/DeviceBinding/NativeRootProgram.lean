-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.NativeRootCandidates
import DeviceBinding.RootClientTrace
import Socket.Proofs.ZK.Entry

/-! # The prepared device as a bounded phase-two oracle computation
Preparation uses ordinary coins. Its signer refusal branch contains no
root queries, and transfer attempts stop at the first successful response. -/

namespace DeviceBinding.NativeRootClient
open Socket Star OracleComp OracleSpec SharedBitLocalPrivacy SharedBitFSPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000

variable {G1 Tom Address X Answer : Type} {cfg : TransferConfig}
  [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
  (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
  (project : Answer → Words C) (w : Witness C)

abbrev Report (G1 Tom Address Answer : Type) (limbs : ℕ) :=
  SharedBitLocalPrivacy.View G1 Tom limbs × List (Address × Answer)

def output (p : Input C) (t : RootProgramming.Client.Evidence Address Answer (Chosen C)) :
    Report G1 Tom Address Answer C.stmt.commitments.length :=
  (readView C p t.1.length t.2,t.1)

noncomputable def program (X : Type) :
    OracleComp (ProverSpec (X ⊕ Address) Answer)
      (Report G1 Tom Address Answer C.stmt.commitments.length) := do
  let p ← liftComp (prepare C w) (ProverSpec (X ⊕ Address) Answer)
  output C p <$> RootProgramming.Client.call X
    ((projectedCandidates C enc project p).take C.sets)

theorem budget :
    IsQueryBoundP (program C enc project w X) (· matches .inr _) C.sets := by
  unfold program
  refine IsQueryBoundP.mono ?_ (Nat.zero_add C.sets).le
  refine isQueryBoundP_bind (n := 0) (m := C.sets) ?_ ?_
  · exact (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp
      (isQueryBoundP_liftComp_zero (H := X ⊕ Address) (Chal := Answer) (prepare C w))
  intro p _
  rw [isQueryBoundP_map_iff]
  have h := (RootProgramming.Client.calls (X := X)
    ((projectedCandidates C enc project p).take C.sets)).mono (List.length_take_le _ _)
  exact (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp h

end DeviceBinding.NativeRootClient
