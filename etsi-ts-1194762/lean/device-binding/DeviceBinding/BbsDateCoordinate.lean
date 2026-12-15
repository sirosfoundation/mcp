-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDateOnline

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

variable {Nonce : Type} (encode : Nonce → Octets)
local notation "R" => C.relation pair sample key sign nd
local notation "Binds" => C.binds pair encode
local notation "View" => K × List (Fin L → Msg) × Nonce × Decorated Output × (Fin 2 → FieldWord)
local notation "Extr" => ExtOut (Decorated Output) (ScalarProofs V)

/-- The selected coordinate is the signed position, not the position in
the commitment view. Compare the public witness actually read by the
algorithm against that same raw record. -/
def Dated (z : View × Extr) : Prop :=
  let p := z.1.2.2.2.1.1
  let j := C.indexes C.date.position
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
    C.date.lo ≤ (C.encode (M j)).val ∧ (C.encode (M j)).val ≤ C.date.hi

theorem dated {z : View × Extr} (acc : (Y).Accepted Binds z.1)
    (got : (Y).PublicExplanation R z) :
    C.Dated pair sample key sign nd encode z := by
  obtain ⟨_,u,M,_,read,_,holds,scan,mem,adm,encoded,raw⟩ := got
  have cfg := (C.check_iff _).mp (Bool.and_eq_true_iff.mp acc.1).1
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
    refine ⟨?_,he,by rw [he]; exact value.2⟩
    exact (List.forall₂_cons.mp ops).1

end DeviceBinding.BbsDate.Config
