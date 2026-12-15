-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.NativeRootProgram
import DeviceBinding.RootClientLaw
import Socket.Proofs.Priv.Perfect

/-! # Single invocation of the actual shared-bit FS device via the public oracle
The only pass-through randomness is the original preparation. Every
attempted response, including rejection, uses the challenger's current cache.
Only the scorer pairs the public return with the resulting cache. -/

namespace DeviceBinding.NativeRootClient
open Socket Star OracleComp OracleSpec SharedBitLocalPrivacy SharedBitFSPrivacy
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000

variable {G1 Tom Address X Answer : Type} {cfg : TransferConfig}
  [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
  (C : Context G1 Tom cfg) (enc : Encoder G1 Tom Address)
  (project : Answer → Words C) (w : Witness C)

def record (before : Cache (X ⊕ Address) Answer)
    (out : Output G1 Tom Address cfg C.stmt.commitments.length Answer) :
    Report G1 Tom Address Answer C.stmt.commitments.length × Cache (X ⊕ Address) Answer :=
  ((out.view,out.entered),Sum.elim (before ∘ Sum.inl) out.cache)

variable [DecidableEq Address] [DecidableEq (X ⊕ Address)] [SampleableType Answer]

theorem execution (before : Cache (X ⊕ Address) Answer) :
    (simulateQ roImpl (program C enc project w X)).run before =
      record C before <$> realProjected C enc project w (before ∘ Sum.inr) := by
  rw [actual]
  simp only [program,simulateQ_bind,StateT.run_bind,roImpl_liftComp,bind_map_left,map_bind]
  refine bind_congr_of_forall_mem_support _ fun p hp => ?_
  rw [List.take_of_length_le (count C enc project w p hp),simulateQ_map,StateT.run_map,
    RootProgramming.Client.execution,Functor.map_map,Functor.map_map]
  rfl

end DeviceBinding.NativeRootClient
