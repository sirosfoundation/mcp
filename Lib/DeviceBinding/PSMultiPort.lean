-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PSShowClaims
import Socket.Credential.MultiRefusal

/-! Mixed service for the ordered PS credential. Only the notice is passed to the observer. -/
namespace DeviceBinding.HonestShows.Multi
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal
open TripleProfile TripleProfile.Swap
open DateComparison.Six (Record VectorKey config contextPs)
open HonestShowGate
open Socket.Credential.MultiUser
open TripleAttribution.ByIssuer
open Pair.Service

set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

abbrev port (GT : Type) [DecidableEq (Address GT)] (C : Installed) : MultiUser.Port where
  Message := Record
  Signature := PS.Signature BlsG1
  Address := HonestShowGate.Address GT
  Word := FieldWord
  Nonce := Nonce
  Table := PTable GT
  Delivery := Held.Delivery GT
  Notice := Notice
  admit := C.admits
  ready := C.Ready
  read x t := (Socket.roStep x).run t
  visible y := (y.1.1,y.2)

structure Schedule (GT : Type) [DecidableEq (Address GT)] (C : Installed) (n : ℕ) (S : Type) where
  steps : VectorKey → List ((port GT C).Step n S)
  first : VectorKey → S
  cap : Port.Caps

variable {GT : Type} [DecidableEq (Address GT)] {C : Installed} {n : ℕ} {S : Type}

def Schedule.game (a : Schedule GT C n S) (pk : VectorKey) : (port GT C).Game n S :=
  ⟨a.steps pk, a.first pk, fun _ => none, a.cap⟩

noncomputable def Schedule.script (a : Schedule GT C n S) (pk : VectorKey) :
    (port GT C).Script n S (fun _ => none) :=
  Port.compile (a.steps pk) (Port.start (port GT C) n (a.first pk) (fun _ => none) a.cap)

omit [DecidableEq (Address GT)] in
theorem empty : CacheSize (fun _ : Address GT => (none : Option FieldWord)) 0 :=
  ⟨[],le_rfl,by simp⟩

theorem single_read (x : Address GT) (t : PTable GT) (b : ℕ) (h : CacheSize t b)
    (y : FieldWord × PTable GT) (hy : y ∈ support ((roStep x).run t)) :
    CacheSize y.2 (b+1) := by
  obtain ⟨l,hl,hm⟩ := h
  exact ⟨x :: l, by simp; omega, fun z hz =>
    (roStep_support x t y hy z hz).elim (fun e => e ▸ List.mem_cons_self)
      (fun hh => List.mem_cons_of_mem _ (hm z hh))⟩

end DeviceBinding.HonestShows.Multi
