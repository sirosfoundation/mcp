-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.PolynomialPseudonymPort
import DeviceBinding.DateRangePort

/-! # The common DATE and pseudonym projection

Both modules see a projection of the same original commitments, digest
and nonce. The projection preserves coefficient order. It may read
the date position again as a polynomial coefficient. -/

namespace DeviceBinding.DatePm
open Socket AcceptedTranscript
set_option exponentiation.threshold 1024
variable {L N k : ℕ} {α : Type}

theorem lookup (signed : Fin N → Fin L) (pos : Fin k → Fin N) :
    (List.ofFn fun i => (pos i).val).filterMap (fun j => (List.ofFn signed)[j]?) =
      List.ofFn (signed ∘ pos) := by
  change (List.ofFn (Fin.val ∘ pos)).filterMap _ = _
  rw [← List.map_ofFn,List.filterMap_map]
  have ok : ((fun j => (List.ofFn signed)[j]?) ∘ Fin.val) =
      (some ∘ signed : Fin N → Option (Fin L)) := by
    funext j
    simp [List.getElem?_ofFn]
  rw [ok,List.filterMap_eq_map,List.map_ofFn]

theorem lookup_values (signed : Fin N → Fin L) (pos : Fin k → Fin N) (v : Fin L → α) :
    (List.ofFn fun i => (pos i).val).filterMap (fun j => ((List.ofFn signed)[j]?).map v) =
      List.ofFn (v ∘ signed ∘ pos) := by
  have t := congrArg (List.map v) (lookup signed pos)
  rw [List.map_filterMap,List.map_ofFn] at t
  exact t

theorem ordered (signed : Fin N → Fin L) (pos : Fin k → Fin N)
    (s : (List.ofFn signed).Nodup) (p : (List.ofFn pos).Nodup) :
    ((List.ofFn fun i => (pos i).val).filterMap
      (fun j => (List.ofFn signed)[j]?)).Nodup := by
  rw [lookup]
  exact List.nodup_ofFn_ofInjective
    ((List.nodup_ofFn.mp s).comp (List.nodup_ofFn.mp p))

structure Input (N : ℕ) where
  commitments : Fin N → BlsG1
  digest : BindingDigest
  nonce : PluginNonce
  nym : BlsG1

namespace Input
variable (u : Input N) (d : DateRangePortConfig N) (p : PolynomialPseudonymPortConfig N k)

def date : DateRangePortStatement := ⟨u.commitments d.position,u.digest,u.nonce⟩
def pm : PolynomialPseudonymPortStatement k :=
  ⟨u.commitments ∘ p.positions,u.nym,u.digest,u.nonce⟩

theorem overlap (i : Fin k) (h : p.positions i = d.position) :
    (u.pm p).commitments i = (u.date d).commitment :=
  congrArg u.commitments h

theorem shared (signed : Fin N → Fin L) (opening : Fin L → BLSScalar × BLSScalar)
    (i : Fin k) (h : p.positions i = d.position) :
    (u.pm p).commitments i = (u.date d).commitment ∧
    (opening ∘ signed ∘ p.positions) i = opening (signed d.position) :=
  ⟨u.overlap d p i h,congrArg (opening ∘ signed) h⟩

end Input
end DeviceBinding.DatePm
