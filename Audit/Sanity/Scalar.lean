import Audit.Sanity.Support
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

def route (pass : Prop) : Honest :=
  ⟨Unit, Unit, Unit, pure (), fun _ => pure (), fun _ _ => pure (),
   fun _ => True, fun _ _ => True, fun _ _ _ => True, fun _ _ _ => pass⟩

-- POS Th.complete
example : instance% (fun h : Th.complete => h (route True) 0 0 0) := by
  classical
  simp [Honest.requirements, Honest.failure, Honest.run, route]

-- NEG Th.complete
example : drop% 1 (fun h : Th.complete => h (route False) 0 0 0) := by
  classical
  simp [Honest.requirements, Honest.failure, Honest.run, route, possible]
  exact ⟨⟨(),rfl⟩,⟨(),rfl⟩,⟨(),rfl⟩⟩

-- POS Lem.rebuild
example : instance% (fun h : Lem.rebuild => h (pure true) (pure true) (pure true)
    (pure true) pure 0 0) := by simp

-- NEG Lem.rebuild
example : drop% 2 (fun h : Lem.rebuild => h (pure true) (pure true) (pure true)
    (pure false) pure 0 0) := by
  simp [apart (show true ≠ false by decide), apart (show false ≠ true by decide)]

-- POS Lem.optionalTransfer
example : instance% (fun h : Lem.optionalTransfer => h (pure true) (pure true) some
    (pure true) (pure true) (pure true) (pure true) pure 0 0 0 0) := by
  classical
  simp [CredProofs.succeeds]

-- NEG Lem.optionalTransfer
example : drop% 4 (fun h : Lem.optionalTransfer => h (pure ()) (pure ()) (fun _ => none)
    (pure true) (pure false) (pure true) (pure false) pure 0 0 0 0) := by
  classical
  simp [CredProofs.succeeds, apart (show true ≠ false by decide)]
end Sanity
