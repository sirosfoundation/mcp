import Paper.Composition
import Paper.Reuse.Core
import Paper.Reuse.Predicates

/-! # VII · Twenty routes for a single fresh presentation

This is a total index. Each reference names a checked theorem with all four
conclusions. The property selects which conclusion to read. A route is a reading
aid, not a second formalization of the theorem. Consult the exact hypotheses
even if only one conclusion is of interest. See Evidence/Matrix.tsv for costs.
-/

namespace Paper.Reuse.Matrix

inductive Change where
  | compose | add | replaceCore | replacePredicate | remove
  deriving DecidableEq, Repr

inductive Property where
  | completeness | knowledge | issuance | privacy
  deriving DecidableEq, Repr

inductive Route where
  | assembly | family | whole
  deriving DecidableEq, Repr

/-- Each column is backed by one conjunction with the relevant hypotheses. -/
def reference : Change → Lean.Name
  | .compose => ``Paper.Composition.selectedMembers
  | .add => ``Paper.Reuse.Predicates.add
  | .replaceCore => ``Paper.Reuse.Core.fourGuarantees
  | .replacePredicate => ``Paper.Reuse.Predicates.replace
  | .remove => ``Paper.Reuse.Predicates.remove

/-- Only the honest rows in the change columns reuse an earlier whole bound. -/
def route : Change → Property → Route
  | .compose, _ => .assembly
  | _, .knowledge | _, .issuance => .family
  | _, .completeness | _, .privacy => .whole

def changes : List Change := [.compose, .add, .replaceCore, .replacePredicate, .remove]

def properties : List Property := [.completeness, .knowledge, .issuance, .privacy]

/-- Every pair is enumerated exactly once by the evidence table audit. -/
def cells : List (Change × Property) := changes.flatMap fun op => properties.map (op, ·)

theorem allCells : cells.length = 20 ∧ cells.Nodup := by decide

end Paper.Reuse.Matrix
