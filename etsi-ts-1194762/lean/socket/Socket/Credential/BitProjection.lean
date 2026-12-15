-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.KnowledgeBitGame
import Socket.Credential.KnowledgeBitAppend
import Socket.Credential.UniformComposition

/-! # Chosen statements with literal uniform prover randomness

The combined prover gets a uniform bit string of its chosen length.
A local prover gets another single uniform string, whose first part
generates the common commitment parameters and the other public
coordinates. Its final part runs the combined prover unchanged. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Raw

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open Individual.BitTape
attribute [local instance] Point.msgEq
variable (x : Point)

abbrev Visible (i : x.Index) := x.U × Others x.S i
abbrev Codes := ∀ i, Code (Visible x i)
abbrev Claim := x.I × x.PK
abbrev Params := x.U × Parameters x.S
abbrev Proof := (Fin x.N → x.G) × Parameters x.Y
abbrev Prover := Algorithm (Params x) (Claim x) (Proof x)
abbrev Reader := Output (Params x) (Composite.Witness x.whole)
abbrev Gate := Class (Params x) (Claim x) (Proof x) (Composite.Witness x.whole)
abbrev Roles := ∀ i : x.Index, Class (x.S i) (x.U × x.X i) (x.Y i) (x.W i)

def rest (i : x.Index) : ProbComp (Visible x i) :=
  Independent.auxiliary x.commit.setup (ceremony x.methods).params i

variable (k : Codes x) {n : ℕ} (p : Prover x n)

noncomputable def cost (i : x.Index) := fee (k i) (rest x i)

theorem coinLaw (i : x.Index) :
    (x.split (prover p) i).coins = paired n (rest x i) := rfl

abbrev Responses (n : ℕ) :=
  ∀ i : x.Index, Output (x.S i) (x.W i) ((k i).length + n)

def localProgram (i : x.Index) :=
  run (x.split (prover p) i) (append (k i) n)

variable (r : Responses x k n)

def readAll : x.Readers (x.Coins (Bits n)) :=
  fun i => Individual.BitTape.read (append (k i) n) (extractor (r i))

def recover : Reader x n :=
  fun h tape => x.recover (prover p) (readAll x k r) () h tape

def report : x.Reporter := x.report (prover p) (readAll x k r)

noncomputable def miss (i : x.Index) :=
  (x.component i).error (pure ()) (prover (localProgram x k p i)) (extractor (r i))

theorem localBound (i : x.Index) :
    x.localLoss (x.split (prover p)) (readAll x k r) i ≤
      miss x k p r i + cost x k i := by
  refine (Individual.BitTape.error (x.component i) (x.split (prover p) i)
    (append (k i) n) (extractor (r i))).trans ?_
  rw [coinLaw x p i]
  exact add_le_add le_rfl (append_fee (k i) n (rest x i))

theorem bound :
    (Composite.task x.whole x.commit).error (pure ()) (prover p)
        (extractor (recover x k p r)) ≤
      (∑ i, miss x k p r i) + (∑ i, cost x k i) + x.breaks (report x k p r) := by
  rw [← Finset.sum_add_distrib]
  exact (x.joint (prover p) (readAll x k r)).trans
    (add_le_add (Finset.sum_le_sum (fun i _ => localBound x k p r i)) le_rfl)

end Socket.Credential.Disclosure.Abstract.Selected.Side.Modular.Raw
