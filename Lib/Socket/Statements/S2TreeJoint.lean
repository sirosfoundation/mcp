-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.LayoutSocket
import Socket.TreeExtractor

/-!
# T0.3 S2 for a mixed layout: the joint meaning and the joint extraction

For a socket whose plugins are pair or tree proofs (`LayoutSocket`, `Socket/LayoutSocket.lean`):

- **(J_T) `jointTreeStatement`** (deterministic): with the core's soundness, every plugin's soundness
  in its slot's form (`PairSound`, or `TreeSound`: `(k₁,…,k_μ)`-special soundness to the plugin's
  meaning) and the wiring, an accepted output under `pk k` with a compatible second core proof and,
  per plugin, right extraction witnesses (a compatible pair, or a transcript tree one of whose
  leaves is the output's proof: `LayoutProof.Good`) has the joint conclusion for `k`;
- `S2TreeWith X ℓ E`: the rerun algorithms `E q` return with probability at least
  `ε − (q + M)·Σ_t κ_t` an accepted output and witnesses that, if the core's key is `pk k`, give
  the joint conclusion for `k`;
- **(S2_T) `s2TreeStatement`** (top): `S2TreeWith` for the tree extractor `treeExtractor`
  (`Socket/TreeExtractor.lean`), named, so that the output is the prover's (an existential
  extractor could ignore its reruns).

S2_T is (XT′) with (J_T) applied to its output; like S2 it needs no cryptographic assumption.

Definitions and statements only; no proofs.
-/

open OracleComp OracleSpec ENNReal

namespace Socket

open Star

variable {F G : Type} [Field F] [AddCommGroup G] [Module F G] {L P M : ℕ}
  {Stmt Proof Commit : Fin M → Type} {H Chal Out : Type}
  {S : StarSetting M Stmt Proof Commit H Chal Out} {I : Issuer F G L}
variable [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]

/-- **(J_T) The joint meaning for a mixed layout** (deterministic). -/
def jointTreeStatement (X : LayoutSocket F G L P S I) : Prop :=
  X.CoreSound → X.PlugSound → X.Wired →
  ∀ (k : I.K) (o : Out) (π₂ : Proof X.core) (w : (p : Fin P) → (X.plug p).Wit S),
    S.ok o = true → X.pkOf (S.stmt X.core o) = I.pk k →
    CompatPair (S.fs X.core) X.coreSlot (S.stmt X.core o) (S.proof X.core o) π₂ →
    (∀ p, (X.plug p).Good S o (w p)) → X.JointConclusion k o π₂ w

/-- **The joint extraction** with the rerun algorithms `E q` (one for each number `q` of hash
queries): for every key `k` and every prover with at most `q` hash queries, under the fixed-tape
reset policy, `ε − (q + M)·Σ_t κ_t ≤ Pr[E q returns an accepted o and witnesses with, if the core's
key is pk k, the joint conclusion for k]`. -/
def S2TreeWith (X : LayoutSocket F G L P S I) (ℓ : ℕ)
    (E : (q : ℕ) → OracleComp (unifSpec + Rewinding.rerunSpec (Fin (q + M) → Chal)
      (RunOut M q Out)) (Option (Out × ((t : Fin (P + 1)) → (X.layout.proof t).Wit S)))) :
    Prop :=
  (∀ t, (X.layout.proof t).Consistent S) → (∀ t, (X.layout.proof t).Bounded ℓ) →
  X.CoreSound → X.PlugSound → X.Wired →
  ∀ (q : ℕ) (k : I.K) (Pv : OracleComp (ProverSpec H Chal) Out),
    IsQueryBoundP Pv (· matches .inr _) q →
      letI : UniformAnswerMeasure ((Unit →ₒ Chal) : OracleSpec _) :=
        UniformAnswerMeasure.ofFiniteNonempty _
      Pr{let b ← starVerifyRun S Pv}[b = true] -
          (q + M) * ∑ t, (X.layout.proof t).kappa (Fintype.card Chal) ≤
        Pr{let r ← Rewinding.fixedTape.attempt (posRun S Pv q) (E q)}[∃ o ws,
          r.1 = some (o, ws) ∧ S.ok o = true ∧ (X.pkOf (S.stmt X.core o) = I.pk k →
            X.JointConclusion k o (ws 0) (fun p => ws p.succ))]

/-- **(S2_T) The joint extraction for a mixed layout** (top): `S2TreeWith` for the tree extractor
`treeExtractor S X.layout q`. -/
def s2TreeStatement (X : LayoutSocket F G L P S I) (ℓ : ℕ) : Prop :=
  S2TreeWith X ℓ (treeExtractor S X.layout)

end Socket
