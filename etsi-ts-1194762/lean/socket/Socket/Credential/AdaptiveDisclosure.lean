-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.RepeatedSetup
import Socket.Credential.SetupMenu

/-! # Adaptive presentation under one sampled public setup

A fixed public menu can include different keys, predicates, coordinate
maps, contexts, and disclosures. Every index determines a public request
and a private witness on each side before the setup is sampled. The
observer can inspect the setup and earlier answers before selecting a
request. All calls reuse that setup and draw fresh private coins.

We charge a request as many times as it is allowed in the menu. A
menu with n distinct options and at most one call can pay for all n.
No uniform guarantee against unrestricted setup-dependent statements
is obtained by this counting argument. -/

namespace Socket.Credential.Disclosure.Abstract.Reuse

open Independent Session Session.Visible OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I H : Type} {L N P : ℕ}
    {S Y : Fin (P+1) → Type}

/-- Requests can demand different witnesses. The types and setup
of the proof algorithms are fixed across the menu. -/
structure Menu (F R U G PK A Context I : Type) (L N P : ℕ)
    (S Y : Fin (P+1) → Type) where
  request : I → Request F PK A Context L N P
  issuer : I → PK
  real : (i : I) → System (R := R) (G := G) (U := U) (request i) S Y
  sim : (i : I) → Simulator (U := U) (G := G) (request i) S Y
  params : U → (j : Fin (P+1)) → ProbComp (S j)
  simParams : U → (j : Fin (P+1)) → ProbComp (S j)
  installed : ∀ i, (real i).params = params
  simulated : ∀ i, (sim i).params = simParams

namespace Menu

variable (M : Menu F R U G PK A Context I L N P S Y) (c : Commitment F R U G)

abbrev Inputs := ∀ i, (M.request i).Witness
def Eligible (w : M.Inputs) (i : I) := (M.request i).Valid (M.issuer i) (w i)

def answerReal (w : M.Inputs) (a : Setup U S) (i : I) :=
  actual (M.request i) c (M.real i) (M.issuer i) (w i) a

def answerSim (a : Setup U S) (i : I) :=
  ideal (M.request i) c (M.sim i) (M.issuer i) a

abbrev Rounds (H I U G : Type) (N : ℕ) (S Y : Fin (P+1) → Type) :=
  Setup U S → List (Visible.Round H I (Response N G Y))

variable (play : Rounds H I U G N S Y) (start : Setup U S → H)

def history (w : M.Inputs) :=
  interact (install c M.params) (M.answerReal c w) play start

def simulatedHistory :=
  interact (install c M.simParams) (M.answerSim c) play start

structure Privacy (slots : List I) (δ : I → Fin (P+1) → ℝ≥0∞) (η : I → Fin N → ℝ≥0∞) : Prop where
  proofs : ∀ i ∈ slots, ∀ u ∈ support c.setup,
    LocalPrivacy (M.request i) c (M.real i) (M.sim i) u (M.issuer i) (δ i)
  hide : ∀ i ∈ slots, ∀ u ∈ support c.setup, ∀ j : Fin N, ∀ m : F,
    distance (c.apply u m <$> c.coins u) (c.dummy u) ≤ η i j

noncomputable def loss (δ : I → Fin (P+1) → ℝ≥0∞) (η : I → Fin N → ℝ≥0∞) (i : I) :=
  (∑ j, δ i j) + ∑ j, η i j

noncomputable def setupLoss := tv (install c M.params) (install c M.simParams)

variable {slots : List I} {δ : I → Fin (P+1) → ℝ≥0∞} {η : I → Fin N → ℝ≥0∞}
    (law : M.Privacy c slots δ η)
include law

theorem single (w : M.Inputs) (valid : ∀ i ∈ slots, M.Eligible w i) (i : I) (hi : i ∈ slots) :
    tv (showWith (install c M.params) (fun a => M.answerReal c w a i))
      (showWith (install c M.simParams) (fun a => M.answerSim c a i)) ≤ loss δ η i := by
  have E := one (M.request i) c (M.real i) (M.sim i) (M.issuer i)
    (δ i) (η i) (law.proofs i hi) (law.hide i hi) (w i) (valid i hi)
  rw [M.installed,M.simulated] at E
  exact E

theorem adaptivePrivacy (w : M.Inputs) (valid : ∀ i ∈ slots, M.Eligible w i)
    (allowed : ∀ a ∈ support (install c M.params),
      Allowed (M.answerSim c) a (play a) (start a) slots) :
    tv (M.history c play start w) (M.simulatedHistory c play start) ≤
      cost slots (fun i => loss δ η i + M.setupLoss c) + M.setupLoss c :=
  reuseDifferent _ _ _ _ play start slots allowed (loss δ η) (M.single c law w valid)

/-- No setup penalty if the visible parameter distributions coincide. -/
theorem adaptiveSameSetup (w : M.Inputs) (valid : ∀ i ∈ slots, M.Eligible w i)
    (allowed : ∀ a ∈ support (install c M.params),
      Allowed (M.answerSim c) a (play a) (start a) slots)
    (h : install c M.params =ᵈ install c M.simParams) :
    tv (M.history c play start w) (M.simulatedHistory c play start) ≤
      cost slots (loss δ η) := by
  let : MeasurableSpace (Setup U S) := ⊤
  have z : M.setupLoss c = 0 := (measureETVDist_eq_zero_iff _ _).mpr h.evalDist_eq
  simpa only [z,add_zero] using M.adaptivePrivacy c play start law w valid allowed

/-- Two holders interact with the same observer. Both holders use
the real parameter law. The local simulators' parameter law may be
different, and no separate setup charge is needed. -/
theorem adaptiveTwo (v w : M.Inputs)
    (hv : ∀ i ∈ slots, M.Eligible v i) (hw : ∀ i ∈ slots, M.Eligible w i)
    (allowed : ∀ a ∈ support (install c M.params),
      Allowed (M.answerReal c w) a (play a) (start a) slots) :
    tv (M.history c play start v) (M.history c play start w) ≤
      cost slots (fun i => 2 * loss δ η i) := by
  refine reuse _ _ _ _ _ slots allowed _ (fun i hi => ?_)
  have E := onePair (M.request i) c (M.real i) (M.sim i) (M.issuer i)
    (δ i) (η i) (law.proofs i hi) (law.hide i hi) (v i) (w i) (hv i hi) (hw i hi)
  rw [M.installed] at E
  exact E

end Menu

end Socket.Credential.Disclosure.Abstract.Reuse
