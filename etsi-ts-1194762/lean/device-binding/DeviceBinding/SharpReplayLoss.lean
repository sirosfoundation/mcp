-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayTrial

/-! First-accepting loss at actual verifier addresses. A prior table is
arbitrary. Only a hit at one of the returned packet's three verifier
queries needs to be charged. The private key is used only in the event.
The quantity q excludes the three calls collecting the verifier words. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
open OracleComp OracleSpec ENNReal
open Socket.Credential

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
variable [DecidableEq Address] (σ : Table) (P : Prover) (q : ℕ)
local notation "V" => setting p d n hash
local notation "A" => augmented p d n hash P
local notation "R" => full p d n hash σ P q
local notation "T" => trial p d n hash σ P q

noncomputable def loss (q : ℕ) : ℝ≥0∞ :=
  ((q + 6) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord

def Fresh (o : Packet) : Prop :=
  ∀ i, σ (key p d n hash o i) = none

omit [DecidableEq Address] in
private theorem subtract {α : Type} (run : ProbComp α) (a b : α → Prop)
    (ε : ℝ≥0∞)
    (h : Pr{let z ← run}[a z] ≤ Pr{let z ← run}[a z ∧ b z] + ε) :
    Pr{let z ← run}[a z ∧ ¬ b z] ≤ ε := by
  have finite : Pr{let z ← run}[a z ∧ b z] ≠ ⊤ := prEvent_ne_top _
  refine (ENNReal.add_le_add_iff_left finite).mp ?_
  rw [← prEvent_eq_prEvent_and_add_prEvent_and_not run a b]
  exact h

theorem fresh_missing (x : BLSScalar)
    (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    Pr{let r ← T}[(Accepted p d n hash x r.1.1 ∧ Fresh p d n hash σ r.1.1.1) ∧
        ¬ Found p d n hash r.1.1 r.1.2] ≤ loss q := by
  let W (o : Decor) := Accepted p d n hash x o ∧ Fresh p d n hash σ o.1
  let E (o : Decor) (w : Words) := (V).accepts o w = true ∧ W o
  have start := game2_le_starVerifyRun (restrictS (V) W) σ A E
    (fun o w h => accepts_restrict W o w h)
  have same : game2 (restrictS (V) W) σ A = game2 (V) σ A := rfl
  rw [same, augmented, Decoration.append_law (V) _ (hash_key p d n hash), prEvent_map] at start
  have hq := isQueryBoundP_cacheFirst σ A (q+3)
    ((isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (calls p d n hash P q bound))
  have win := tsub_le_iff_right.mp
    (FirstAccepting.firstAcceptingPair (V) slots 1 BbsDate.ell (mult p d n hash)
      slot_bound (q+3) (simulateQ (cacheFirst σ) A) hq W).1
  rw [← Trace.forget_law,prEvent_map] at win
  refine subtract T (fun r => W r.1.1) (fun r => Found p d n hash r.1.1 r.1.2) (loss q) ?_
  have law := (original_law p d n hash σ P q bound).prEvent_eq W
  rw [prEvent_map] at law
  rw [law]
  refine le_trans (b := Pr{let z ← Decoration.original (key p d n hash) σ P}[
    E z z.2 ∧ ∀ i, σ ((V).hashOf i z) = none]) ?_ (start.trans (win.trans ?_))
  · apply prEvent_mono
    intro z h
    refine ⟨⟨((decision p d n hash x z).mp h.1).1,h⟩,?_⟩
    intro i
    exact (hash_key p d n hash z.1 z.2 i).symm ▸ h.2 i
  · rw [trial,prEvent_map]
    refine add_le_add ?_ (le_of_eq ?_)
    · refine prEvent_mono_of_support _ _ _ ?_
      rintro r hr ⟨o,b,h,_,w,pairs⟩
      have eq := (Trace.same_original (V) slots (q+3) (simulateQ (cacheFirst σ) A) hr h).1
      change W r.1.1.1 ∧ Found p d n hash r.1.1.1 (r.1.2.map fun t => siblings t.2)
      change r.1.2 = some (o,b) at h
      rw [eq,h]
      exact ⟨w, siblings b, rfl, native p d n hash o b pairs⟩
    · unfold loss
      have equal : ((↑(1 : ℕ) * (↑(q+3) + ↑(3 : ℕ))) : ℝ≥0∞) = q + 6 := by
        push_cast
        ring
      exact congrArg (fun y : ℝ≥0∞ => y * BbsDate.ell / Fintype.card FieldWord) equal

theorem empty_missing (x : BLSScalar)
    (bound : IsQueryBoundP P (fun t => t.isRight = true) q) :
    Pr{let r ← trial p d n hash (fun _ => none) P q}[Accepted p d n hash x r.1.1 ∧
        ¬ Found p d n hash r.1.1 r.1.2] ≤ loss q :=
  (prEvent_mono _ _ _ fun _ h => ⟨⟨h.1,fun _ => rfl⟩,h.2⟩).trans
    (fresh_missing p d n hash (fun _ => none) P q x bound)

end DeviceBinding.SharpDate.Replay
