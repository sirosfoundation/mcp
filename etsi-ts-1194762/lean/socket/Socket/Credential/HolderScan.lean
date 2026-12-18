-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Init

/-!
The challenger scans its successful issuance records. A subject can be a
holder public point for a fixed issuer and domain, or a tuple including
these fields. The scan receives the subject and value recovered from the
same original presentation. Nothing here gives the reader access to the log.
-/
namespace Socket.Credential.HolderScan

variable {Row H M V : Type} [DecidableEq H] [DecidableEq V]
  (subject : Row → H) (raw : Row → M) (enc : M → V)
  (log : List Row) (h : H) (v : V)

/-- Successful raw records for the selected holder, in original order. -/
def forHolder : List M :=
  (log.filter fun r => decide (subject r = h)).map raw

/-- Select one original row, with its issuer reply and any other metadata intact. -/
def scan : Option Row :=
  log.find? fun r => decide (subject r = h ∧ enc (raw r) = v)

theorem mem_forHolder (m : M) :
    m ∈ forHolder subject raw log h ↔
      ∃ r ∈ log, subject r = h ∧ raw r = m := by
  simp [forHolder, List.mem_map, and_assoc]

/-- The value-only scan can operate on the holder-specific projection. -/
theorem scan_projection :
    (scan subject raw enc log h v).map raw =
      (forHolder subject raw log h).find? (fun m => decide (enc m = v)) := by
  unfold forHolder scan
  rw [List.find?_map, List.find?_filter]
  simp

/-- A hit identifies one successful record with both required fields. -/
theorem scan_some {r : Row} (found : scan subject raw enc log h v = some r) :
    r ∈ log ∧ subject r = h ∧ enc (raw r) = v := by
  unfold scan at found
  have hit := List.find?_some found
  exact ⟨List.mem_of_find?_eq_some found, of_decide_eq_true hit⟩

/-- A match of the projected scan lifts to the very row picked by the joint scan. -/
theorem lift_match {m : M}
    (found : (forHolder subject raw log h).find? (fun x => decide (enc x = v)) = some m) :
    ∃ r, scan subject raw enc log h v = some r ∧ r ∈ log ∧
      subject r = h ∧ raw r = m ∧ enc m = v := by
  rw [← scan_projection] at found
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.mp found
  obtain ⟨mem, subj, val⟩ := scan_some subject raw enc log h v hr
  exact ⟨r, hr, mem, subj, rfl, val⟩

/-- The issuer game's freshness test must concern the joint identifier. -/
theorem scan_none :
    scan subject raw enc log h v = none ↔
      (h,v) ∉ log.map (fun r => (subject r, enc (raw r))) := by
  simp [scan, List.find?_eq_none, List.mem_map, Prod.mk.injEq]

theorem fresh_projection :
    v ∉ (forHolder subject raw log h).map enc ↔
      (h,v) ∉ log.map (fun r => (subject r, enc (raw r))) := by
  rw [← scan_none subject raw enc log h v]
  simp [scan, List.find?_eq_none, List.mem_map, mem_forHolder]
  constructor
  · intro f r hr hs
    exact f (raw r) r hr hs rfl
  · intro f m r hr hs he
    subst m
    exact f r hr hs

/-- A later successful issuance cannot displace the first joint match. -/
theorem first_kept (tail : List Row) {r : Row}
    (found : scan subject raw enc log h v = some r) :
    scan subject raw enc (log ++ tail) h v = some r := by
  unfold scan at *
  rw [List.find?_append, found]
  rfl

end Socket.Credential.HolderScan
