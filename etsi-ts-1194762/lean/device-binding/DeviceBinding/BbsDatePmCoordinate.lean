-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmPublic
import Socket.Credential.JointPublic

/-! # The polynomial and date use the retained BBS record

The issuer log authenticates the encoded vector. A successful return
retains a valid authenticator, without claiming equality to the
signature bytes originally issued. The polynomial witness is the actual
ordered vector of pairs, including each blinding. -/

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

variable {Nonce : Type} (encode : Nonce → Octets)
local notation "R" => C.relation pair sample key sign nd
local notation "Binds" => C.binds pair encode
local notation "View" => K × List (Fin L → Msg) × Nonce × Decorated Output × (Fin 3 → FieldWord)
local notation "Extr" => ExtOut (Decorated Output) (ScalarProofs V)


def polynomial (m : Fin L → BLSScalar) : BlsG1 :=
  Pseudonym.polynomialValue C.pm.scopeScalar
    (fun j => m (C.indexes (C.pm.positions j))) • C.pm.scopePoint

theorem coefficients (o : Decorated Output) (π : ∀ i, ScalarProofs V i)
    (u : (Y).frame.CompositeWitness)
    (exactOutput : (Y).frame.ExactReturns o ((Y).core o (π 0)) ((Y).read o π) u) :
    (u.aux 1 : Pseudonym.Openings BLSScalar k) =
        fun i => let j := C.indexes (C.pm.positions i)
                 (u.core.values j,u.blind j) := by
  have returned := exactOutput.2.2 1
  let f := Pseudonym.extract o.1.pmProof (π 2).1
  let op := fun j => (u.core.values j,u.blind j)
  change Sum.inl (List.ofFn f,f) = (Sum.inl
    (((C.pm.wire.filterMap fun b => (List.ofFn C.indexes)[b]?).map op),
      (u.aux 1 : Pseudonym.Openings BLSScalar k)) :
        (List (BLSScalar × BLSScalar) × Pseudonym.Openings BLSScalar k) ⊕ Empty) at returned
  have eq := Prod.mk.inj (Sum.inl.inj returned)
  have he := eq.1
  unfold PolynomialPseudonymPortConfig.wire at he
  rw [DatePm.lookup,List.map_ofFn] at he
  exact eq.2.symm.trans (List.ofFn_injective he)

def Recovered (z : View × Extr) : Prop :=
  let p := z.1.2.2.2.1.1
  let j := C.indexes C.date.position
  (Y).PublicExplanation R z ∧
  ∃ (u : (Y).frame.CompositeWitness) (M : Fin L → Msg),
    (Y).witnessReading z.2 = some u ∧ (Y).frame.scan z.1.2.1 u.core.values = some M ∧
    M ∈ z.1.2.1 ∧ C.admits M ∧ u.core.values = C.encode ∘ M ∧
    (∀ a ∈ p.disclosed, M a.1 = a.2) ∧
    C.issuer = (key z.1.1).publicKey ∧
    octets p.statement.nonce.val = encode z.1.2.2.1 ∧
    Bbs.publicEquation pair C.setup.bp2 C.setup.generators C.issuer.point
      C.issuer.domain (C.encode ∘ M) u.core.witness ∧
    Opens C.pg (p.statement.fields.commitments C.date.position) (C.encode (M j),u.blind j) ∧
    (C.encode (M j)).val = (u.aux 0).1 ∧
    (C.date.lo ≤ (C.encode (M j)).val ∧ (C.encode (M j)).val ≤ C.date.hi) ∧
    C.polynomial (C.encode ∘ M) = p.nym ∧
    ∀ i, let j := C.indexes (C.pm.positions i)
         u.aux 1 i = (C.encode (M j),u.blind j)

theorem decoded {z : View × Extr} (acc : (Y).Accepted Binds z.1)
    (got : (Y).PublicExplanation R z) :
    C.Recovered pair sample key sign nd encode z := by
  refine ⟨got,?_⟩
  obtain ⟨π,u,M,_,read,actual,holds,scan,mem,adm,encoded,raw⟩ := got
  have cfg := (C.toConfig.check_iff z.1.2.2.2.1.1.toPacket).mp (Bool.and_eq_true_iff.mp acc.1).1
  have nv := (C.nonce pair encode _ _).mp acc.2.2
  refine ⟨u,M,read,scan,mem,adm,encoded,raw,acc.2.1,nv,?_,?_⟩
  · change u.core.values = C.encode ∘ M at encoded
    rw [← encoded,← cfg.1]
    exact holds.2.2.1
  · let j := C.indexes C.date.position
    let o := z.1.2.2.2.1
    have ids : (Y).frame.selectedCoordinates o 0 = [j] := by
      change [C.date.position.val].filterMap (fun b => (List.ofFn C.indexes)[b]?) = [j]
      simp [List.getElem?_ofFn,C.date.position.isLt,j]
    have localDate := holds.2.2.2.2.2 0
    have ops := localDate.2.2.1
    have value := localDate.2.2.2
    rw [ids,List.map_singleton,encoded] at ops value
    change [(C.encode (M j)).val] = [(u.aux 0).1] ∧ C.date.lo ≤ (u.aux 0).1 ∧
      (u.aux 0).1 ≤ C.date.hi at value
    have he := List.singleton_inj.mp value.1
    refine ⟨(List.forall₂_cons.mp ops).1,he,?_,?_⟩
    · rw [he]
      exact value.2
    have coeff := C.coefficients pair sample key sign nd o π u actual
    rw [encoded] at coeff
    refine ⟨?_,congrFun coeff⟩
    have pm := (holds.2.2.2.2.2 1).2.2.2.2
    change Pseudonym.polynomialValue C.pm.scopeScalar
      (fun i => (u.aux 1 i).1) • C.pm.scopePoint = o.1.nym at pm
    rw [coeff] at pm
    exact pm

end DeviceBinding.BbsDatePm.Config
