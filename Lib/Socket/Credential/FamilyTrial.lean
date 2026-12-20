-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Socket.Credential.Decoration
import Socket.Credential.TraceLimit

/-! Any number of public challenges may be consumed by the credential.
A secret gate can restrict the scored event. The program and its replay
never need to evaluate that gate. Every original outcome is retained. -/

namespace Socket.Credential.Blocks
open OracleComp OracleSpec ENNReal Star
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
variable {m : ℕ} {Stmt Proof Commit : Fin m → Type} {H Chal Out : Type}
  [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal]
local notation "Packet" => (Out × (Fin m → Chal))
variable (V : StarSetting m Stmt Proof Commit H Chal (Out × (Fin m → Chal)))
  (κ : Fin m → PairSlot Chal) (key : Out → Fin m → H)
  (σ : Cache H Chal) (P : OracleComp (ProverSpec H Chal) Out) (q : ℕ)
local notation "A" => Decoration.append key P

omit [DecidableEq H] [DecidableEq Chal] [Fintype Chal] [Inhabited Chal] [SampleableType Chal] in
theorem appendBound (bound : IsQueryBoundP P (· matches .inr _) q) :
    IsQueryBoundP A (· matches .inr _) (q + m) := by
  refine isQueryBoundP_bind bound (fun o _ => ?_)
  exact isQueryBoundP_bind (m := 0) (WordReader.calls (R := Chal) (key o))
    (fun _ _ => isQueryBoundP_pure _ _ 0)

noncomputable def attempts : ProbComp ((Packet × Option (∀ i, Proof i)) × ℕ) :=
  (fun r => ((r.1.1.1,r.1.2.map Prod.snd),r.2)) <$> (Trace.replay V κ (q + m) (simulateQ (cacheFirst σ) (Decoration.append key P)))


variable (correct : ∀ o a i, V.hashOf i (o,a) = key o i)
    (bound : IsQueryBoundP P (· matches .inr _) q)

include correct bound in
theorem marginal : (fun r => r.1.1) <$> (attempts V κ key σ P q) =ᵈ Decoration.original key σ P := by
  have law := Trace.original_law V κ σ A (q+m)
    (isQueryBoundP_cacheFirst σ A (q+m)
      (appendBound key P q bound))
  rw [Decoration.append_law V _ correct] at law
  have h := law.map Prod.fst
  have id' : (fun z : Packet => z) <$> Decoration.original key σ P =
      Decoration.original key σ P := id_map _
  simp only [attempts,Functor.map_map,Trace.fromLive,id'] at h ⊢
  exact h

theorem budget {d : ℕ} (mult : HashMult V d) :
    expRuns (attempts V κ key σ P q) ≤ 1 + (d * (↑(q+m) + ↑m) : ℝ≥0∞) := by
  have X := FirstAccepting.extract_cost V κ d mult (q+m) (simulateQ (cacheFirst σ) A)
  rw [← Trace.forget_law, expRuns_eq_expectedCalls] at X
  have h := Rewinding.expectedCalls_map_output Prod.snd (Trace.replay V κ (q + m) (simulateQ (cacheFirst σ) (Decoration.append key P)))
  have e := Rewinding.expectedCalls_map_output (fun r => (r.1.1,r.2.map Prod.snd))
    (Trace.replay V κ (q+m) (simulateQ (cacheFirst σ) A))
  rw [expRuns_eq_expectedCalls,attempts,e]
  rw [h] at X
  exact X

def collected (o : Packet) (r : Option (∀ i, Proof i)) : Prop :=
  ∃ b, r = some b ∧ CompatPairs V κ o b

end Socket.Credential.Blocks
