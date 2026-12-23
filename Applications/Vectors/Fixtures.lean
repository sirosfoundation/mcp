-- SPDX-License-Identifier: Apache-2.0
import Applications.Vectors.Wiring
import DeviceBinding.ThreeLayouts
import DeviceBinding.SharpSixProfile
import DeviceBinding.SharpEligibilityRanges

/-! Logical fixtures. Entries are zero based. Each equality to a
configuration is checked on the actual functions in the application. -/
namespace Applications.Vectors
open DeviceBinding
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.FourWallet
open Socket Star
set_option autoImplicit false
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def single : Wiring := ⟨6,[0],[1,2],[[0]]⟩
def principal : Wiring := ⟨6,[0],[1,2,3],[[0],[1,2]]⟩
def overlap : Wiring := ⟨6,[0],[1,2],[[0],[1,0]]⟩
def permuted : Wiring := ⟨6,[0],[2,1],[[0],[1,0]]⟩
def issued : Wiring := ⟨5,[0,1],[2,3],[[1]]⟩

theorem single_source :
    let l := DateComparison.Six.Sharp.vector
    let a := DatePm.Example.datePort
    single = ⟨6,ids (List.ofFn l.rev),ids (List.ofFn l.pos),[[a.position.val]]⟩ ∧
    (a.lo,a.hi) = (0,40176) := by
  exact ⟨rfl,rfl⟩

/-- This records the actual slot maps even for the non-monotone example. -/
def native {N : Nat} (c : PSDatePm.Config 6 N 1 2 BLSScalar) : Wiring :=
  ⟨6,ids (List.ofFn c.rev), ids (List.ofFn c.pos),
    [[c.date.position.val],ids (List.ofFn c.pm.positions)]⟩

theorem layouts (p : Parameters) :
    principal = native (DatePm.Disjoint.ps p) ∧
    overlap = native (DatePm.Ordered.ps p) ∧
    permuted = native (DatePm.Example.ps p) := ⟨rfl,rfl,rfl⟩

/-- BBS supplies its slot map and both predicate ports. The public
disclosure list here comes from the PS profile. The keyed core uses
that list and the same PM parameter alongside its own configuration. -/
theorem sameInputs {N : Nat} (b : BbsDatePm.Config 6 N 2 BLSScalar)
    (p : PSDatePm.Config 6 N 1 2 BLSScalar) (same : DatePm.SameConfig b p)
    (gens : Socket.Credential.SharpVec.Bases BlsG1 6)
    (issuer : BlsG1) (domain : Octets) :
    let k := DatePm.Three.keyed p gens issuer domain
    native p = ⟨6,ids (List.ofFn p.rev),ids (List.ofFn b.indexes),
      [[b.date.position.val],ids (List.ofFn b.pm.positions)]⟩ ∧
    native p = ⟨6,ids (List.ofFn k.layout.rev),ids (List.ofFn k.layout.pos),
      [[k.date.position.val],ids (List.ofFn p.pm.positions)]⟩ := by
  dsimp only
  rw [same.pos,same.date,same.pm]
  exact ⟨rfl,rfl⟩

/-- The expected local coordinates are signed positions, in order. -/
theorem ordered :
    single.lookup = some [[1]] ∧
    principal.lookup = some [[1],[2,3]] ∧
    overlap.lookup = some [[1],[2,1]] ∧
    permuted.lookup = some [[2],[1,2]] ∧
    issued.lookup = some [[3]] := by decide

open DeviceBinding.SharpVec.Honest.Example
open DeviceBinding.SharpVec.Honest.Example.Ranges

def values (side : Bool) : List Nat :=
  if side then [1,2,4,2,8] else [1,2,3,1,7]
def bounds (upper : Bool) : Nat × Nat := if upper then (2,3) else (0,1)
def field (side : Bool) : Nat := if side then 2 else 1

theorem records (side : Bool) :
    values side = List.ofFn (fun j => (raw side j).val) ∧
    field side = (raw side 3).val ∧ (values side)[3]? = some (field side) ∧
    field side ≤ 3 := by
  cases side <;> decide

theorem request (q : Bool) :
    issued = ⟨5,ids (List.ofFn layout.rev), ids (List.ofFn layout.pos),
      [[(window q).position.val]]⟩ ∧
    bounds q = ((window q).lo,(window q).hi) := by
  cases q <;> exact ⟨rfl,rfl⟩

def eligible (q side : Bool) : Bool :=
  decide ((bounds q).1 ≤ field side ∧ field side ≤ (bounds q).2)

theorem eligible_iff (q side : Bool) :
    eligible q side = true ↔ Allows q (raw side) := by
  simp only [eligible,decide_eq_true_eq,(request q).2,(records side).2.1,Allows]

theorem four_cells (q side : Bool) : eligible q side = true ↔ q = side :=
  (eligible_iff q side).trans (allows_iff q side)

def invalid : List (String × Wiring) :=
  [("duplicate-disclosure",{ single with disclosed := [0,0] }),
   ("duplicate-commitment",{ single with committed := [1,1] }),
   ("disclosed-and-committed",{ single with disclosed := [1] }),
   ("duplicate-local-slot",{ overlap with picks := [[0],[1,1]] }),
   ("slot-out-of-bounds",{ single with picks := [[2]] }),
   ("signed-index-out-of-bounds",{ single with committed := [1,6] }),
   ("disclosure-out-of-bounds",{ single with disclosed := [6] })]

theorem invalid_rejected : invalid.all (fun r => r.2.lookup.isNone) = true := by decide

end Applications.Vectors
