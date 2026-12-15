-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.IssuedTape

/-! # Local challenges with access to the actual issuing interface

The prefix may choose signing requests after inspecting the full
public setup. The policy, the signer and the fresh post-issuance
nonce are unchanged. Only the marginal at one fixed challenge is
identified. No independence of successes or of the readers is used. -/

namespace Socket.Credential.Disclosure.Abstract.Issuance.Shared

open OracleComp OracleSpec ENNReal Independent MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G Raw Context T State A B Nonce Claim : Type}
  {L N P : ℕ} {S Y : Fin (P+1) → Type} {I : Scheme F L}
  (d : Layout F R U G Raw I.Public I.Auth Context Nonce Claim L N S Y)
  (c : Commitment F R U G) (j : Machine I A B State)
  (b : Wallet Raw A B U I.Public T G Nonce Claim L N S Y)

local notation "Input" => Data I.Public U T Nonce S
local notation "Base" => I.Key × List (Record Raw L) × Input

variable {Z : Fin (P+1) → Type} (k : Ceremony U S Z)
local notation "Draw" => Parameters S × Parameters Z
local notation "Call" => (I.Key × T × List (Record Raw L)) × Nonce

variable (e : TapeReaders d T Z)

/-- The subexperiment uses one fresh local challenge and a fresh tape
for generating all other public parameters. Its extractor receives the
prover's retained public state. Only the analysis records the issuer
key and the successful raw issuance log. -/
noncomputable def challenged (i : Fin (P+1)) (r : TapeReader d T Z i) :
    ProbComp (One d b i) := do
  let u ← c.setup
  let a ← k.params u i
  let t ← packages k.draw
  let s := k.install u i a t
  let y ← issued d j b u s
  let z := row I u s y
  let w ← r u a t z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 (b.after z.2.2).1
  pure ⟨z,w⟩

noncomputable def challengeError (i : Fin (P+1)) (r : TapeReader d T Z i) :=
  Pr{let z ← challenged d c j b k i r}[Miss d c b i z.1.2.2 z.2]

noncomputable def projected (i : Fin (P+1)) (u : U) (x : Draw) :
    ProbComp (One d b i) := do
  let y ← issued d j b u x.1
  let z := row I u x.1 y
  let w ← e i u (x.1 i) x.2 z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 (b.after z.2.2).1
  pure ⟨z,w⟩

theorem marked_eq (i : Fin (P+1)) :
    (do let u ← c.setup
        k.marked u i >>= projected d j b e i u) = challenged d c j b k i (e i) := by
  simp only [challenged,Ceremony.marked,projected,bind_assoc,pure_bind,Ceremony.given]

theorem evaluate_projection (i : Fin (P+1)) (u : U) (x : Draw) :
    select d b i <$> evaluate d j b k e u x =ᵈ
      (k.replace i x >>= projected d j b e i u) := by
  rw [evaluate,map_bind]
  refine EvalDistEq.trans (EvalDistEq.bind_right _ (fun y =>
    entry d b k e (row I u x.1 y) x.2 i)) ?_
  simp only [useTape,Ceremony.replace,projected,bind_assoc,pure_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_bind_swap (issued d j b u x.1) (k.draw i)
    (fun y a => do
      let z := row I u x.1 y
      let w ← e i u (x.1 i) (Function.update x.2 i a)
        z.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2 (b.after z.2.2).1
      pure (⟨z,w⟩ : One d b i)))
  refine EvalDistEq.bind_right _ fun y => ?_
  erw [map_bind]
  refine EvalDistEq.bind_right _ fun a => ?_
  erw [map_eq_bind_pure_comp]
  exact EvalDistEq.rfl

theorem exact_challenge (i : Fin (P+1)) :
    select d b i <$> auxiliary d c j b k e =ᵈ challenged d c j b k i (e i) := by
  rw [← marked_eq d c j b k e i,auxiliary,map_bind]
  refine EvalDistEq.bind_right _ fun u => ?_
  refine EvalDistEq.trans ?_ ((k.one_challenge u i).bind_left (projected d j b e i u))
  rw [map_bind,bind_assoc]
  exact EvalDistEq.bind_right _ (evaluate_projection d j b k e i u)

theorem errors (h : d.params = k.params) :
    Pr{let z ← recorded d c j b k e}[failed d c b z] ≤
      (∑ i, challengeError d c j b k i (e i)) + k.fee c.setup := by
  let : MeasurableSpace (Full d b) := ⊤
  have D := measure_absDiff_apply_le_measureETVDist
    (recorded d c j b k e) (auxiliary d c j b k e)
    (s := {z | failed d c b z}) MeasurableSet.of_discrete
  rw [← prEvent_eq_evalDist_of_discrete _ (failed d c b),
      ← prEvent_eq_evalDist_of_discrete _ (failed d c b)] at D
  refine (ENNReal.absDiff_le_iff.mp D).1.trans
    (add_le_add ?_ (setup_distance d c j b k e h))
  unfold failed
  refine (prEvent_exists_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [challengeError,← (exact_challenge d c j b k e i).prEvent_eq,prEvent_map]
  exact le_rfl

end Socket.Credential.Disclosure.Abstract.Issuance.Shared
