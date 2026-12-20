-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyObservation

/-! A fixed starting table and one actual honest read. The query
addresses are determined before any replies. The complete raw reply
triple can always be recovered from a release with its final cache. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

namespace FixedPrior

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential) (r : Honest.Draw d)

local notation "Q" => Honest.queries p d n hash cyclic w r
local notation "A" => Honest.answer p d n hash cyclic w r
local notation "K" => Honest.keep p w r.t r.rho
local notation "F" => front p d n hash (walletPoints p n w r.t r.rho)
local notation "Empty" => (fun _ : Address => (none : Option FieldWord))

def reply (old : Option FieldWord) : ProbComp FieldWord :=
  match old with
  | none => $ᵗ FieldWord
  | some a => pure a

def decode (o : Packet) (t : Table) : Extended :=
  let q := keys p d n hash o
  ⟨o,Honest.total t (q 0),Honest.total t (q 1),Honest.total t (q 2)⟩

variable [DecidableEq Address] (start : Table)

theorem one_read (j : Address) :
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
    Honest.readPacket p d n hash cyclic w start r = (do
      let a ← reply (start (Q 0))
      let b ← reply (start (Q 1))
      let c ← reply (start (Q 2))
      pure (install p d n hash start ⟨A a b c,a,b,c⟩)) := by
  obtain ⟨ba,ca,cb⟩ := Honest.distinct_queries p d n hash cyclic w r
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
  simp only [bind_assoc,pure_bind,install,keys_answer]

theorem readback (a b c : FieldWord) :
    let o := A a b c
    decode p d n hash o (install p d n hash start ⟨o,a,b,c⟩).2 = ⟨o,a,b,c⟩ := by
  obtain ⟨ba,ca,cb⟩ := Honest.distinct_queries p d n hash cyclic w r
  simp only [decode,install,keys_answer,Honest.total,
    Function.update_of_ne (Ne.symm ca),Function.update_of_ne (Ne.symm ba),
    Function.update_of_ne (Ne.symm cb),Function.update_self,Option.getD_some]

end FixedPrior

end DeviceBinding.SharpDate.Privacy
