-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDateSound
import Socket.Credential.BbsPublic

namespace DeviceBinding.BbsDate.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {L N : ℕ} {Msg : Type} (C : Config L N Msg)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

local notation "Output" => Packet L N Msg
local notation "I" => C.setup.issuerModel sample key sign
local notation "V" => C.ports pair
local notation "S" => setting V C.check


local notation "B" => C.bbs pair sample key sign nd
local notation "X" => socket V C.check C.pg B (C.plugin pair)
local notation "Disc" => (fun z : Decorated Output => Packet.disclosed (Prod.fst z))
local notation "Y" => Bbs.adapter X C.encode C.admits Disc

noncomputable def predicate : (p : Fin 1) → ScalarStatements V p.succ → List BLSScalar → ((X).meaning p).Wit → Prop := by
  refine Fin.cases ?_ (fun j => Fin.elim0 j)
  exact fun _ values w => values.map ZMod.val = [w.1] ∧ C.date.lo ≤ w.1 ∧ w.1 ≤ C.date.hi

noncomputable def relation : (Y).frame.PublicRelation :=
  Bbs.publicRelation pair C.setup.bp2 X C.encode C.admits Disc ConfiguredBbsPublicKey.point
    (C.predicate pair sample key sign nd)

theorem implements (k : K) :
    (Y).frame.Implements (C.relation pair sample key sign nd) k := by
  refine Bbs.publicImplements pair C.setup.bp2 X C.encode C.admits Disc ConfiguredBbsPublicKey.point
    (C.predicate pair sample key sign nd) k rfl ?_
  intro p stmt ops w _ h
  fin_cases p
  have ok := C.date.packed_relation C.pg stmt ops w h
  change (ops.map Prod.fst).map ZMod.val = [w.1] ∧ C.date.lo ≤ w.1 ∧ w.1 ≤ C.date.hi
  rw [List.map_map]
  exact ok

variable {Nonce : Type} (encode : Nonce → Octets)
def binds : (i : Fin 2) → ScalarStatements V i → Nonce → Prop := by
  refine Fin.cases ?_ (fun j => ?_)
  · exact fun s n => octets s.nonce.val = encode n
  · refine Fin.cases ?_ (fun h => Fin.elim0 h) j
    exact fun s n => s.nonce.val = encode n

theorem oneNonce [Fintype Nonce] (inj : Function.Injective encode) :
    NonceBound (C.binds pair encode) (fun _ => 1) := by
  classical
  intro i s
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ea := (Finset.mem_filter.mp ha).2
  have eb := (Finset.mem_filter.mp hb).2
  fin_cases i
  · exact inj (Eq.trans (Eq.symm ea) eb)
  · exact inj (Eq.trans (Eq.symm ea) eb)

theorem nonce (o : Decorated Output) (n : Nonce) :
    (∀ i, C.binds pair encode i ((S).stmt i o) n) ↔ octets o.1.statement.nonce.val = encode n := by
  refine ⟨fun h => h 0,?_⟩
  intro h i
  fin_cases i <;> exact h

end DeviceBinding.BbsDate.Config
