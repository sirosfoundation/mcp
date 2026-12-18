-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecWords
import DeviceBinding.SharpVecComplete

/-! Reconstruction of the three logical reads. The presented packet
determines each key. A cached reply is used without resampling and
the reconstructed table records the actual full words in wallet order. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec OracleComp OracleSpec
open SharpDate.Privacy.FixedPrior (reply)
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Honest.Draw p) [DecidableEq (Address L N D)]
    (start : Honest.Table L N D)

local notation "Q" => Honest.queries p n hash cyclic w r
local notation "A" => Honest.answer p n hash cyclic w r
local notation "K" => Honest.keep p w r.t r.rho

def install (z : Extended L N D) : Honest.Result L N D :=
  let q := Honest.readQueries p n hash z.packet
  (some z.packet,
    Function.update (Function.update (Function.update start
      (q 0) (some z.holderWord)) (q 1) (some z.validityWord)) (q 2) (some z.dateWord))

theorem one_read (j : Address L N D) :
    (roStep j).run start = (do
      let a ← reply (start j)
      pure (a,Function.update start j (some a))) := by
  cases h : start j with
  | none => exact PSDate.Config.fresh_step _ _ h
  | some a =>
    have eq : Function.update start j (some a) = start := by
      rw [← h,Function.update_eq_self]
    simp [roStep,h,StateT.run_bind,StateT.run_get,reply,eq]

theorem three_reads (pass : K = true) :
    Honest.readPacket p n hash cyclic w start r = (do
      let a ← reply (start (Q 0))
      let b ← reply (start (Q 1))
      let c ← reply (start (Q 2))
      pure (install p n hash start ⟨A a b c,a,b,c⟩)) := by
  obtain ⟨ba,ca,cb⟩ := Honest.distinct_queries p n hash cyclic w r
  simp only [Honest.readPacket,pass,ite_true]
  rw [one_read]
  simp only [bind_assoc,pure_bind]
  congr 1
  funext a
  rw [one_read,Function.update_of_ne ba]
  simp only [bind_assoc,pure_bind]
  congr 1
  funext b
  rw [one_read,Function.update_of_ne cb,Function.update_of_ne ca]
  simp only [bind_assoc,pure_bind,install,Honest.readback]

theorem read_install (freshRows : ∀ i, start (Q i) = none) (pass : K = true) :
    Honest.readPacket p n hash cyclic w start r = (do
      let a ← $ᵗ FieldWord
      let b ← $ᵗ FieldWord
      let c ← $ᵗ FieldWord
      pure (install p n hash start ⟨A a b c,a,b,c⟩)) := by
  rw [three_reads p n hash cyclic w r start pass]
  simp only [freshRows,reply]

end DeviceBinding.SharpVec.Privacy
