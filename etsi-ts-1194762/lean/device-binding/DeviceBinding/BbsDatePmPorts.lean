-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmPair
import DeviceBinding.BbsDateSound
import DeviceBinding.PolynomialPseudonymPort

/-! # BBS, DATE and polynomial pseudonym on one commitment vector

The signed order maps slots to credential indices. The two projections
may overlap. The issuer policy covers each pseudonym seed, regardless
of whether that same signed value is consumed in the date proof. -/

namespace DeviceBinding.BbsDatePm
open Star Socket AcceptedTranscript
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

structure Config (L N k : ℕ) (Msg : Type) extends BbsDate.Config L N Msg where
  pm : PolynomialPseudonymPortConfig N k
  uniqueSeeds : (List.ofFn pm.positions).Nodup
  seedRule : ∀ M, admits M → ∀ j, encode (M (indexes (pm.positions j))) ≠ 0

structure Packet (L N k : ℕ) (Msg : Type) extends BbsDate.Packet L N Msg where
  nym : BlsG1
  pmProof : Pseudonym.Proof BLSScalar k

namespace Config
variable {L N k : ℕ} {Msg : Type} (C : Config L N k Msg)
local notation "Output" => Packet L N k Msg

def dateView (o : Output) := C.toConfig.dateView o.toPacket
def pmView (o : Output) : PolynomialPseudonymPortStatement k :=
  ⟨o.statement.fields.commitments ∘ C.pm.positions,o.nym,o.digest,(C.dateView o).nonce⟩

noncomputable def check (o : Output) : Bool := C.toConfig.check o.toPacket

theorem overlap (o : Output) (i : Fin k) (h : C.pm.positions i = C.date.position) :
    (C.pmView o).commitments i = (C.dateView o).commitment ∧
    C.indexes (C.pm.positions i) = C.indexes C.date.position := by
  exact ⟨congrArg o.statement.fields.commitments h,congrArg C.indexes h⟩

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (pair : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

def corePort : ScalarVerifierPort Output where
  Stmt := G9.RuntimeBbsStatement L N
  Proof := Agm.Bbs.Proof BLSScalar
  Commit := BbsPortFirst N
  fs := (C.toConfig.corePort pair).fs
  statement o := o.statement
  proof o := o.bbs
  payload := (C.toConfig.corePort pair).payload
  payload_inj := (C.toConfig.corePort pair).payload_inj

noncomputable def ports : Fin 3 → ScalarVerifierPort Output :=
  Fin.cases (C.corePort pair) (Fin.cases
    (C.date.verifierPort C.pg C.dateView (fun o => o.dateProof))
    (fun _ => C.pm.verifierPort C.pg C.pmView Packet.pmProof))

noncomputable def plugins : (i : Fin 2) → ScalarPluginPort (C.ports pair i.succ) C.pg := by
  refine Fin.cases ?_ (fun j => ?_)
  · exact C.date.pluginPort C.pg C.dateView (fun o => o.dateProof)
  · refine Fin.cases ?_ (fun h => Fin.elim0 h) j
    exact C.pm.pluginPort C.pg C.pmView Packet.pmProof

variable {K : Type} (sample : ProbComp K) (key : K → ConfiguredBbsSigningKey C.setup)
    (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
    (nd : ∀ a, pair a C.setup.bp2 = 0 → a = 0)

noncomputable def bbs : ScalarCorePort (C.ports pair 0) (C.setup.issuerModel sample key sign) C.pg where
  sg := C.setup.generators
  commitments s := List.ofFn s.fields.commitments
  committedIndexes _ := List.ofFn C.indexes
  disclosed s := bbsSocketDisclosures L (s.fields.native (C.toConfig.request s.nonce.val))
  domain s := s.fields.domain
  pk _ := C.issuer
  extract s := (C.toConfig.bbs pair sample key sign nd).extract s
  sound := (C.toConfig.bbs pair sample key sign nd).sound

end Config
end DeviceBinding.BbsDatePm
