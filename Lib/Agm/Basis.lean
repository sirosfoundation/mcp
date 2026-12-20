-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import VCVio.CryptoFoundations.GroupModel.Interaction

/-!
# B0.1 Explanations and explicit relations over the received G1 elements

The algebraic group model over G1 (Fuchsbauer, Kiltz and Loss, CRYPTO 2018), in VCV-io's form
(`GroupModel.Interaction`): the prover has received a chronological list `B` of G1 elements (the
honest generators, then every G1 element in a reply: hash-to-curve outputs and issued
signatures). Every G1 element it sends comes with an **explanation**, a coefficient list `v` with
`v.length = B.length` and `evaluate v B` equal to the element (`ExplainsAll`, VCV-io's
`Explained.Valid` for one sort).

Explanation vectors are also read as functions `ℕ → F` (`vecOf`, zero beyond the list), so that
they can be added and scaled (`evalV`). An **explicit relation** among `B` (`IsRelation`) is a
coefficient list, no longer than `B`, with a nonzero entry, whose combination of `B` vanishes.

Definitions only; no proofs.
-/

namespace Agm

open GroupModel.Interaction

/-- The one group sort of the G1 algebraic group model (G2 and GT values are plain data:
modelling choice M2, Type 3, no efficient map from G2 to G1). -/
abbrev Grp (G : Type) : Unit → Type := fun _ => G

variable {F G : Type}

section defs
variable [Zero F] [AddCommMonoid G] [SMul F G]

/-- `E` explains the list `xs` over the received elements `B`, entry by entry: VCV-io's validity
condition for one sort (`Explained.Valid`). -/
def ExplainsAll (B : List G) (E : List (List F)) (xs : List G) : Prop :=
  List.Forall₂ (fun g v => v.length = B.length ∧ evaluate v B = g) xs E

/-- An explanation list read as a coefficient function, zero beyond its length. -/
def vecOf (v : List F) : ℕ → F := fun k => v.getD k 0

/-- Evaluate a coefficient function over the received elements `B` (coefficients at positions
`≥ B.length` are ignored). -/
def evalV (u : ℕ → F) (B : List G) : G :=
  (B.mapIdx fun k g => u k • g).sum

/-- The coefficient list of `u` over the first `n` received elements. -/
def toList (u : ℕ → F) (n : ℕ) : List F := List.ofFn fun k : Fin n => u k

/-- **An explicit relation among the received elements `B`**: a coefficient list no longer than
`B`, with a nonzero entry, whose combination of `B` vanishes. With `B` the honest generators and
the hash-to-curve outputs it is a discrete-logarithm relation (`Agm/RelDL.lean`); with issued
signatures in `B` it may also expose the issuer key (`Agm/Bbs/KeyRec.lean`,
`Agm/Bbs/Reductions.lean`). -/
def IsRelation (B : List G) (v : List F) : Prop :=
  (∃ a ∈ v, a ≠ 0) ∧ v.length ≤ B.length ∧ evaluate v B = 0

/-- `IsRelation` is decidable (the extractor's `relOf` tests it). -/
instance [DecidableEq F] [DecidableEq G] (B : List G) (v : List F) : Decidable (IsRelation B v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end defs

/-- The `k`-th entry of a vector indexed by `Fin n`, `0` beyond `n`. -/
def getF {α : Type} [Zero α] {n : ℕ} (v : Fin n → α) (k : ℕ) : α :=
  if h : k < n then v ⟨k, h⟩ else 0

/-- The explanation at position `k` of `E`, read as a coefficient function (`0` if absent). -/
def eAt [Zero F] (E : List (List F)) (k : ℕ) : ℕ → F := vecOf (E.getD k [])

end Agm
