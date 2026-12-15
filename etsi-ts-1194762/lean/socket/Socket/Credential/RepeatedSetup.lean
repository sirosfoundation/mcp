-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AbstractCommitment
import Socket.Credential.VisibleSetup

/-! # Separating the public setup from a single presentation

Each visible setup contains commitment parameters and the local public
parameters for the core and all plugins. After installation, every call
draws a new commitment tape and new proof coins, reusing those public
parameters. Only the simulator may change the local setup laws. -/

namespace Socket.Credential.Disclosure.Abstract.Reuse

open Independent Session Session.Visible OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context : Type} {L N P : ℕ}
    (X : Request F PK A Context L N P) (c : Commitment F R U G)
    {S Y : Fin (P+1) → Type}
    (d : System (R := R) (G := G) (U := U) X S Y)
    (s : Simulator (G := G) (U := U) X S Y) (pk : PK)

abbrev Setup (U : Type) (S : Fin (P+1) → Type) := U × (∀ i, S i)
abbrev Response (N : ℕ) (G : Type) (Y : Fin (P+1) → Type) := (Fin N → G) × (∀ i, Y i)

def install (params : U → (i : Fin (P+1)) → ProbComp (S i)) : ProbComp (Setup U S) :=
  showWith c.setup (fun a => packages (params a))

def actual (w : X.Witness) (a : Setup U S) : ProbComp (Response N G Y) := do
  let r ← c.tape N a.1
  let v := view X c a.1 w r
  let y ← packages (fun i => d.prove a.1 pk i (a.2 i) (X.publicInput i v)
    (openings X w r i) (X.secrets w i))
  pure (v,y)

def ideal (a : Setup U S) : ProbComp (Response N G Y) := do
  let v ← c.zeros N a.1
  let y ← packages (fun i => s.prove a.1 pk i (a.2 i) (X.publicInput i v))
  pure (v,y)

def split (z : U × Transcript N G S Y) : Setup U S × Response N G Y :=
  ((z.1,fun i => (z.2.2 i).1),z.2.1,fun i => (z.2.2 i).2)

def restore (a : Setup U S) (y : Response N G Y) : U × Transcript N G S Y :=
  (a.1,y.1,Independent.zip a.2 y.2)

theorem restore_split (z : U × Transcript N G S Y) : restore (split z).1 (split z).2 = z := rfl

theorem actual_eq (w : X.Witness) :
    showWith (install c d.params) (actual X c d pk w) =
      split <$> present X c d pk w := by
  simp only [showWith,install,actual,present,presentAt,twoStage,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,pure_bind]
  rfl

theorem ideal_eq :
    showWith (install c s.params) (ideal X c s pk) =
      split <$> simulate X c s pk := by
  simp only [showWith,install,ideal,simulate,simulateAt,twoStage,map_eq_bind_pure_comp,
    Function.comp_def,bind_assoc,pure_bind]
  rfl

/-- A one-call hypothesis on local proofs and local public parameters
suffices. There is no need to condition those hypotheses on a fixed
tuple of public keys for the individual proof systems. -/
theorem one (δ : Fin (P+1) → ℝ≥0∞) (η : Fin N → ℝ≥0∞)
    (proofs : ∀ a ∈ support c.setup, LocalPrivacy X c d s a pk δ)
    (hide : ∀ a ∈ support c.setup, ∀ i : Fin N, ∀ m : F,
      distance (c.apply a m <$> c.coins a) (c.dummy a) ≤ η i)
    (w : X.Witness) (h : X.Valid pk w) :
    tv (showWith (install c d.params) (actual X c d pk w))
      (showWith (install c s.params) (ideal X c s pk)) ≤
      (∑ i, δ i) + ∑ j, η j := by
  rw [actual_eq,ideal_eq]
  exact (distance_map _ _ _).trans (privacy X c d s pk δ η proofs hide w h)

theorem onePair (δ : Fin (P+1) → ℝ≥0∞) (η : Fin N → ℝ≥0∞)
    (proofs : ∀ a ∈ support c.setup, LocalPrivacy X c d s a pk δ)
    (hide : ∀ a ∈ support c.setup, ∀ i : Fin N, ∀ m : F,
      distance (c.apply a m <$> c.coins a) (c.dummy a) ≤ η i)
    (v w : X.Witness) (hv : X.Valid pk v) (hw : X.Valid pk w) :
    tv (showWith (install c d.params) (actual X c d pk v))
      (showWith (install c d.params) (actual X c d pk w)) ≤
      2 * ((∑ i, δ i) + ∑ j, η j) := by
  let : MeasurableSpace (Setup U S × Response N G Y) := ⊤
  rw [two_mul]
  have e := one X c d s pk δ η proofs hide
  exact (measureETVDist_triangle _ (showWith (install c s.params) (ideal X c s pk)) _).trans
    (add_le_add (e v hv) ((measureETVDist_comm _ _).trans_le (e w hw)))

theorem passes (ε : Fin (P+1) → ℝ≥0∞)
    (each : ∀ a ∈ support c.setup, LocalCompleteness X c d a pk ε)
    (w : X.Witness) (h : X.Valid pk w) :
    Pr{let z ← showWith (install c d.params) (actual X c d pk w)}[¬
      accepted X d z.1.1 pk (restore z.1 z.2).2] ≤ ∑ i, ε i := by
  rw [actual_eq,prEvent_map]
  exact completeness X c d pk ε each w h

end Socket.Credential.Disclosure.Abstract.Reuse
