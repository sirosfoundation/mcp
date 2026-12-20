-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmSound

/-! # Public verification with a range and a polynomial at the issued positions

Expose the actual pseudonym coefficients in their registered order,
the packed date interval and the BBS authentication equation. The
blinders agree even where a position occurs in both modules. -/
namespace DeviceBinding.BbsDatePm.Config
open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

variable {L N k : ℕ} {Msg : Type} (C : Config L N k Msg)
  {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
  (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
  (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

local notation "Output" => Packet L N k Msg
local notation "I" => C.setup.issuerModel sample key sign
local notation "V" => C.ports pair
local notation "S" => setting V C.check

local notation "B" => C.bbs pair sample key sign nd
local notation "X" => socket V C.check C.pg B (C.plugins pair)
local notation "Disc" => (fun z : Decorated Output => BbsDate.Packet.disclosed (Packet.toPacket (Prod.fst z)))
local notation "Y" => Bbs.adapter X C.encode C.admits Disc


noncomputable def predicate :
    (i : Fin 2) → ScalarStatements V i.succ → List BLSScalar → ((X).meaning i).Wit → Prop := by
  refine Fin.cases ?_ (fun j => ?_)
  · exact fun _ values w => values.map ZMod.val = [w.1] ∧ C.date.lo ≤ w.1 ∧ w.1 ≤ C.date.hi
  · refine Fin.cases ?_ (fun h => Fin.elim0 h) j
    exact fun s values w => values = List.ofFn (fun j => (w j).1) ∧
      Pseudonym.polynomialValue C.pm.scopeScalar (fun j => (w j).1) • C.pm.scopePoint = s.nym

noncomputable def relation : (Y).frame.PublicRelation :=
  Bbs.publicRelation pair C.setup.bp2 X C.encode C.admits Disc ConfiguredBbsPublicKey.point
    (C.predicate pair sample key sign nd)

theorem implements (keySample : K) :
    (Y).frame.Implements (C.relation pair sample key sign nd) keySample := by
  refine Bbs.publicImplements pair C.setup.bp2 X C.encode C.admits Disc ConfiguredBbsPublicKey.point
    (C.predicate pair sample key sign nd) keySample rfl ?_
  intro p stmt ops w _ h
  fin_cases p
  · have ok := C.date.packed_relation C.pg stmt ops w h
    change (ops.map Prod.fst).map ZMod.val = [w.1] ∧ C.date.lo ≤ w.1 ∧ w.1 ≤ C.date.hi
    rw [List.map_map]
    exact ok
  · obtain ⟨eq,value⟩ := (C.pm.polynomial_relation stmt ops w).mp h
    refine ⟨?_,value⟩
    rw [eq]
    change Fin k → BLSScalar × BLSScalar at w
    exact List.map_ofFn (f := (w : Fin k → BLSScalar × BLSScalar)) (g := Prod.fst)

variable {Nonce : Type} (encode : Nonce → Octets)
def binds : (i : Fin 3) → ScalarStatements V i → Nonce → Prop := by
  refine Fin.cases ?_ (fun j => ?_)
  · exact fun s n => octets s.nonce.val = encode n
  · refine Fin.cases ?_ (fun q => ?_) j
    · exact fun s n => s.nonce.val = encode n
    · refine Fin.cases ?_ (fun h => Fin.elim0 h) q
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

  · exact inj (Eq.trans (Eq.symm ea) eb)

theorem nonce (o : Decorated Output) (n : Nonce) :
    (∀ i, C.binds pair encode i ((S).stmt i o) n) ↔ octets o.1.statement.nonce.val = encode n := by
  refine ⟨fun h => h 0,?_⟩
  intro h i
  fin_cases i <;> exact h

end DeviceBinding.BbsDatePm.Config
