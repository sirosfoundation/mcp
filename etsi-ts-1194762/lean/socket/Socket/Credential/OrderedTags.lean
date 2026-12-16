-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.OrderedJoint
import Socket.Credential.OrderedFixed
import Socket.Credential.OrderedIsolation

/-! # Finite tagged providers with a common public preparation

Every provider chooses its own local address type and simulator.
It may make repeated, adaptive calls, including before a refusal.
With separate tags, a cover for the *initial* provider domain suffices.
Earlier components cannot create a new hit there. The complete result
includes both the decision and the actual final table.
-/

namespace Socket.Credential.Ordered
open OracleComp OracleSpec OracleObservation ENNReal

variable {ι W F H R : Type} {A : ι → Type}

variable {D E : ι → Type}

/-- Local simulation receives a public packet prefix, never W. -/
abbrev Simulators (F : Type) (A D : ι → Type) (R : Type) :=
  (i : ι) → Packet F A → ProbComp (Option (A i) × Cache (D i) R)

variable (tags : ∀ i, OracleImage.Partition (D i) (E i) H)
    (L : Providers W F A D R) (M : Simulators F A D R)

def taggedModel : Model F A H R :=
  fun i x σ => LocalCache.install (tags i) σ <$> M i x

theorem tagged_preserves : Preserves (taggedModel tags M) := by
  intro i x σ t ht
  rw [taggedModel,support_map] at ht
  obtain ⟨z,_,rfl⟩ := ht
  exact LocalCache.install_extends _ _ _

def Separated (order : List ι) : Prop :=
  ∀ past i, Next order past i → ∀ j ∈ past, ∀ x y, (tags j).left x ≠ (tags i).left y

variable [DecidableEq H] [SampleableType R] [∀ i, DecidableEq (D i)]
    (σ : Cache H R) (p : ProbComp (Private W F A H R)) (q : ProbComp (Shown F A H R))
    (order : List ι) (eligible : ι → W → Packet F A → Prop)
    (δ β : ι → ℝ≥0∞) (old : (i : ι) → Finset (D i))

/-- The footprint term concerns a distinct cell in the fresh local run.
The actual initial table need not be finite outside the reachable region. -/
structure FreshRole (i : ι) (w : W) (x : Packet F A) : Prop where
  distance : Session.tv (LocalCache.fresh (L i w x)) (M i x) ≤ δ i
  covers : LocalCache.Covers (L i w x) (OracleImage.project (tags i).left σ) (old i)
  rare : ∀ a ∈ old i, LocalCache.visit (L i w x) a ≤ β i

omit [DecidableEq H] in
theorem vacant (i : ι) (w : W) (x : Packet F A)
    (empty : ∀ a, σ ((tags i).left a) = none)
    (law : Session.tv (LocalCache.fresh (L i w x)) (M i x) ≤ δ i) :
    FreshRole tags L M σ δ (fun _ => 0) (fun _ => ∅) i w x := by
  refine ⟨law,?_,by simp⟩
  intro z _ k hk
  simp [OracleImage.project,empty] at hk

variable (init : ∀ t ∈ support p, t.2 = σ)
    (sep : Separated tags order)
    (inputs : ∀ past i, Next order past i → ∀ x w τ,
      (some (x,w),τ) ∈ support (process (taggedProver tags L) p past) → eligible i w x)
    (law : ∀ i w x, eligible i w x → FreshRole tags L M σ δ β old i w x)

include init sep inputs law

theorem at_tag (past : List ι) (i : ι) (atRole : Next order past i) :
    Local (taggedProver tags L) (taggedModel tags M)
      (process (taggedProver tags L) p past) (visible (taggedModel tags M) q past)
      i (fun _ _ => δ i + (old i).card * β i) := by
  intro x w τ realRun _
  have role := law i w x (inputs past i atRole x w τ realRun)
  have prior : OracleImage.project (tags i).left τ = OracleImage.project (tags i).left σ :=
    isolation tags L p σ past i init (sep past i atRole) _ realRun
  exact LocalCache.tagged_cover (tags i) τ (L i w x) (M i x) role.distance (old i)
    (by rw [prior]; exact role.covers) role.rare

/-- Sufficient local conditions for the two guarantees, with one public
observer and one real execution. The profile supplies the local fixed-oracle
check for the translated prover and the actual public verifier. -/
theorem compose [Fintype R] [Inhabited R] (V : Observer F A H R)
    (ready : F → Sigma A → Prop) (cached : Bool) (ε : ι → ℝ≥0∞)
    (fixed : ∀ i w x, eligible i w x →
      FixedRole V ready cached (taggedProver tags L) i w x (ε i))
    (gate : Releases V ready order) :
    Pr{let y ← real V (taggedProver tags L) p order}[¬ Success cached y] ≤
      Pr{let z ← p}[¬ Good V ready cached [] z] + (order.map ε).sum ∧
    Session.tv (real V (taggedProver tags L) p order)
        (ideal V (taggedModel tags M) q order) ≤
      Session.tv (expose <$> p) q + (order.map (fun i => δ i + (old i).card * β i)).sum := by
  refine joint V _ _ p q order ready cached ε _ ?_
    gate (at_tag tags L M σ p q order eligible δ β old init sep inputs law)
  intro past i e
  exact honest_fixed V ready cached _ p past i (ε i) (eligible i)
    (fun x w τ h _ => inputs past i e x w τ h) (fixed i)

end Socket.Credential.Ordered
