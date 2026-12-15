-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PluginPairWallet
import Socket.Credential.PluginProjection

/-! # Incremental privacy on a shared lazy cache

The public prefix includes the projected old packet (or abort) and
the entire table. Private payloads may differ or be correlated with
earlier proofs. Only reachable pairs with equal public prefixes require
comparison. There is no fresh-table assumption. -/

namespace Socket.Credential.Pair.Extension

open Star OracleComp OracleSpec ENNReal

variable {F G Msg H Chal Out Packet : Type} {L P : ℕ} {I : Scheme F L}
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out}
  (X : Pair I G Msg S) (A : Frame.Addition F G Out Packet)
  (D : Extension A H Chal L Msg)

local notation "Y" => D.install X A
local notation "V" => D.setting (S := S) A

open Session MeasureTheory

variable {W W' : Type} [DecidableEq H] [SampleableType Chal]
  (R : D.Packing A)
  (pr : Prover H Chal A.Stmt W D.Body)
  (other : Prover H Chal A.Stmt W' D.Body)
  (p : ProbComp (Before Out W H Chal))
  (q : ProbComp (Before Out W' H Chal))

/-- The expected new charge counts no aborted prefixes. It is averaged
on the second experiment. Overlap between the selected wires is free
of any statistical independence premise on the two private payloads. -/
theorem weighted (cost : Out → W' → Cache H Chal → ℝ≥0∞)
    (close : ∀ o w w' σ, (some (o,w),σ) ∈ support p → (some (o,w'),σ) ∈ support q →
      tv ((simulateQ roImpl (pr (R.target o) w)).run σ)
        ((simulateQ roImpl (other (R.target o) w')).run σ) ≤ cost o w' σ) :
    tv (wallet A D R pr p) (wallet A D R other q) ≤
      tv (expose <$> p) (expose <$> q) +
      average q (fun z => z.1.elim 0 (fun y => cost y.1 y.2 z.2)) := by
  let : MeasurableSpace (After D.Body H Chal) := ⊤
  let : MeasurableSpace (After Packet H Chal) := ⊤
  refine projected_bind p q expose expose (resume A D R pr) (resume A D R other) _ ?_
  rintro ⟨_ | ⟨o,w⟩,σ⟩ hp ⟨_ | ⟨o',w'⟩,τ⟩ hq e
  · simp [expose] at e
    subst τ
    exact (same _).le
  · cases e
  · cases e
  · simp [expose] at e
    obtain ⟨rfl,rfl⟩ := e
    rw [resume,resume]
    exact (measureETVDist_map_le _ _ _ Measurable.of_discrete).trans
      (close o w w' σ hp hq)

/-- The actual prover-side slot hypothesis gives a single additive
charge on top of the old visible law. The cache bound includes every
previous answer, including those from discarded attempts. -/
theorem privacy [DecidableEq Chal] (q' : ProbComp (Before Out W H Chal))
    (rel : A.Stmt → W → Prop) (n : ℕ) {ε δ β : ℝ≥0∞}
    (prior : tv (expose <$> p) (expose <$> q') ≤ ε)
    (slot : PrivStat rel pr δ β)
    (eligible : ∀ o w v σ, (some (o,w),σ) ∈ support p → (some (o,v),σ) ∈ support q' →
      rel (R.target o) w ∧ rel (R.target o) v ∧ CacheSize σ n) :
    tv (wallet A D R pr p) (wallet A D R pr q') ≤ ε + (δ + n * β) := by
  refine (D.weighted A R pr pr p q' (fun _ _ _ => δ + n * β) ?_).trans
    (add_le_add prior (average_le _ _ ?_))
  · intro o w v σ hp hq
    obtain ⟨x,y,h⟩ := eligible o w v σ hp hq
    exact slot _ _ _ x y σ n h
  · rintro ⟨_ | _,_⟩ _
    · exact zero_le
    · exact le_rfl

/-- A simulator extends a simulated prefix without access to W. A
failed prefix stays failed, with every prior lookup still visible. -/
def simulate (call : Out → Cache H Chal → ProbComp (After D.Body H Chal))
    (sim : ProbComp (After Out H Chal)) : ProbComp (After Packet H Chal) :=
  sim >>= fun z => match z.1 with
    | none => pure (none,z.2)
    | some o => finish A D R o <$> call o z.2

/-- Only the added component needs a new simulator. The same total
simulation algorithm must be valid at all matched visible prefixes. -/
theorem simulation (call : Out → Cache H Chal → ProbComp (After D.Body H Chal))
    (sim : ProbComp (After Out H Chal)) {ε δ : ℝ≥0∞}
    (prior : tv (expose <$> p) sim ≤ ε)
    (slot : ∀ o w σ, (some (o,w),σ) ∈ support p → (some o,σ) ∈ support sim →
      tv ((simulateQ roImpl (pr (R.target o) w)).run σ) (call o σ) ≤ δ) :
    tv (wallet A D R pr p) (simulate A D R call sim) ≤ ε + δ := by
  let : MeasurableSpace (After D.Body H Chal) := ⊤
  let : MeasurableSpace (After Packet H Chal) := ⊤
  let go (z : After Out H Chal) := match z.1 with
    | none => (pure (none,z.2) : ProbComp (After Packet H Chal))
    | some o => finish A D R o <$> call o z.2
  have cmp : tv (expose <$> p) (id <$> sim) ≤ ε := by simpa using prior
  refine (projected_bind p sim expose id (resume A D R pr) go (fun _ => δ) ?_).trans
    (add_le_add cmp (average_le _ _ (fun _ _ => le_rfl)))
  rintro ⟨_ | ⟨o,w⟩,σ⟩ hp z hz e
  · rw [← id_eq z, ← e]
    exact (same _).le.trans zero_le
  · rw [← id_eq z, ← e] at hz ⊢
    exact (measureETVDist_map_le _ _ (finish A D R o) Measurable.of_discrete).trans
      (slot o w σ hp hz)

end Socket.Credential.Pair.Extension
