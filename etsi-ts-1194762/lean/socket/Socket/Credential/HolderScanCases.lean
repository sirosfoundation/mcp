-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.HolderScan

/-! Regressions at the boundary between authentication and a log of successes. -/
namespace Socket.Credential.HolderScan

variable {Row H M V : Type} [DecidableEq H] [DecidableEq V]
  (subject : Row → H) (raw : Row → M) (enc : M → V)

/-- In a single-entry log an attribute-only hit can come from the wrong holder. -/
theorem wrong_holder (r : Row) (h : H) (diff : subject r ≠ h) :
    ([r].map raw).find? (fun m => decide (enc m = enc (raw r))) = some (raw r) ∧
    scan subject raw enc [r] h (enc (raw r)) = none := by
  simp [scan, diff]

/-- Checking the holder after choosing a value-only hit can lose a real match.
The two issuances may even have identical raw attributes. -/
theorem later_match (a b : Row) (distinct : subject a ≠ subject b)
    (same : enc (raw a) = enc (raw b)) :
    [a,b].find? (fun r => decide (enc (raw r) = enc (raw b))) = some a ∧
    scan subject raw enc [a,b] (subject b) (enc (raw b)) = some b := by
  simp [scan, same, distinct]

/-- Duplicate values do not require unique issuance. Even identical rows
contribute twice to the selected log. -/
theorem duplicate (r : Row) :
    forHolder subject raw [r,r] (subject r) = [raw r,raw r] ∧
    scan subject raw enc [r,r] (subject r) (enc (raw r)) = some r := by
  simp [forHolder, scan]

/-- Two separate membership tests can each succeed when no single row works. -/
theorem split_match (a b : Row) (distinct : subject a ≠ subject b)
    (different : enc (raw a) ≠ enc (raw b)) :
    subject a ∈ [a,b].map subject ∧ enc (raw b) ∈ [a,b].map (enc ∘ raw) ∧
    scan subject raw enc [a,b] (subject a) (enc (raw b)) = none := by
  simp [scan, Ne.symm distinct, different]

end Socket.Credential.HolderScan
