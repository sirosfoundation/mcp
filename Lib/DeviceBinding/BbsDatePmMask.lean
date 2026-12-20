-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsDatePmCoordinate
import DeviceBinding.BbsDateAdaptive

/-! # Adding the pseudonym to an actual BBS and DATE output

The wallet maps the coefficient positions into the hidden-message
vector of the BBS proof. The public recovery theorem instead indexes
the full signed record. Both projections use exactly the commitment
order, also when the date occurs as a coefficient. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192
variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "Mask" => Pseudonym.Openings BLSScalar k
local notation "PairView" => BbsDate.Decorated (BbsDate.Packet L N Msg)
local notation "Triple" => Decorated (Packet L N k Msg)

def seedOpen : Mask :=
  fun i => (w.messages (p.stmt.indices (C.pm.positions i)),w.openings (C.pm.positions i))

def nym : BlsG1 :=
  Pseudonym.polynomialValue C.pm.scopeScalar (fun i => (C.seedOpen p w i).1) • C.pm.scopePoint

structure ValidSeed : Prop where
  count : 1 ≤ k
  op : C.pm.scopePoint ≠ 0
  bp : C.pm.basePoint ≠ 0
  nz : C.nym p w ≠ 0
  diff : C.nym p w ≠ C.pm.basePoint
  nonzero : ∀ i, (C.seedOpen p w i).1 ≠ 0

def second (mask : Mask) :=
  ∑ i, (mask i).1 • (C.pm.scopeScalar ^ i.val • C.pm.scopePoint)
def keep (mask : Mask) : Bool := decide (C.second mask ≠ 0)

def words (a b c : FieldWord) : Fin 3 → FieldWord :=
  Fin.cases a (fun i => Fin.cases (motive := fun _ : Fin 2 => FieldWord) b (fun _ => c) i)

def join (o : PairView) (z : BlsG1) (c : FieldWord) (response : Mask) : Triple :=
  (⟨o.1,z,scalarAnswer c,response⟩,words (o.2 0) (o.2 1) c)

def pmStatement (o : PairView) (z : BlsG1) : PolynomialPseudonymPortStatement k :=
  ⟨o.1.statement.fields.commitments ∘ C.pm.positions,z,o.1.digest,(C.toConfig.dateView o.1).nonce⟩

def Aligned (o : PairView) : Prop :=
  ∀ i, Opens C.pg (o.1.statement.fields.commitments i)
    (w.messages (p.stmt.indices i),w.openings i)

theorem validWitness (o : PairView) (ok : C.ValidSeed p w) (opened : C.Aligned p w o) :
    Pseudonym.ValidWitness C.pg (C.pm.native (C.pmStatement o (C.nym p w))) (C.seedOpen p w) := by
  refine ⟨⟨ok.count,C.pm.countBound,ok.op,ok.bp,ok.nz,ok.diff⟩,ok.nonzero,Prod.ext ?_ ?_⟩
  · funext i
    exact Eq.symm (opened (C.pm.positions i))
  · exact Pseudonym.weighted_sum_eq_polynomial _
      (fun i => (C.seedOpen p w i).1)

theorem abort_le (ok : C.ValidSeed p w) :
    Pr{let mask ← $ᵗ Mask}[C.keep mask ≠ true] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  let a := C.seedOpen p w
  let s : Pseudonym.Statement BLSScalar BlsG1 k :=
    ⟨C.pm.scopePoint,C.pm.scopeScalar,C.pm.basePoint,0,C.nym p w⟩
  let T := (LinearMap.snd BLSScalar (Fin k → BlsG1) BlsG1).comp (Pseudonym.representation C.pg s)
  have ne : T a ≠ 0 := by
    have eq : T a = C.nym p w := Pseudonym.weighted_sum_eq_polynomial s (fun j => (a j).1)
    exact ne_of_eq_of_ne eq ok.nz
  refine (prEvent_mono _ _ (fun b => T b = 0) (fun b fail => ?_)).trans ?_
  · by_contra hb
    exact fail (decide_eq_true (show C.second b ≠ 0 from hb))
  · simpa only [ZMod.card] using Pseudonym.uniform_linear_fiber_le T a ne 0

end DeviceBinding.BbsDatePm.Config
