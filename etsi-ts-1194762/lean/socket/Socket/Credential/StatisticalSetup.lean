-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.CompositeSystem
import Socket.Credential.StatisticalCommitment

/-! # What the dummy simulator must hide on the admitted statements

For each true instance the discrepancy of the displayed commitments
with their public parameters survives in the whole output. Local
simulation errors bound the rest. Exact local simulation gives a
necessary and sufficient statement at every statistical tolerance. -/

namespace Socket.Credential.Disclosure.Abstract.Selected.Side.Composite

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G PK A Context I T : Type} {L N P : ℕ}
    {S Z Y : Fin (P+1) → Type}
variable {k : Ceremony U S Z}
    (m : Protocol F R U G PK A Context I L N P S Z Y k)
    (c : Commitment F R U G)

variable {X W : Fin (P+1) → Type}
    {f : ∀ i, Individual.Task U (S i) (X i) (Y i) (W i)}
    (d : ∀ i, Installed m c i (f i))

variable (dummy : F) (x : I) (pk : PK) (w : (m.request x).Witness)

theorem setupLower :
    setupLoss (m.request x) c w dummy ≤
      distance ((protocol m c d dummy).honest () (x,pk) ⟨x,w⟩)
        ((protocol m c d dummy).fake () (x,pk)) := by
  let : MeasurableSpace (U × (Fin N → G)) := ⊤
  rw [real,simulated]
  let see := fun z : (U × Parameters S) × (Fin N → G) × Parameters Y => (z.1.1,z.2.1)
  have D := distance_map see
    (publish <$> present (m.request x) c (m.system x) pk w)
    (publish <$> simulate (m.request x) (c.withDummy dummy) (simulation m c d x) pk)
  simp only [Functor.map_map] at D
  exact (measureETVDist_congr (shownReal (m.request x) c (m.system x) pk w).symm
    (shownSimulated (m.request x) c (simulation m c d x) pk dummy).symm).trans_le D

theorem setupUpper (ok : (m.request x).Valid pk w)
    (δ : Fin (P+1) → ℝ≥0∞) (loc : ∀ i, (d i).proof.Private (δ i)) :
    distance ((protocol m c d dummy).honest () (x,pk) ⟨x,w⟩)
      ((protocol m c d dummy).fake () (x,pk)) ≤
        (∑ i, δ i) + setupLoss (m.request x) c w dummy := by
  rw [real,simulated]
  exact (distance_map _ _ _).trans (statisticalCommitment (m.request x) c (m.system x)
    (simulation m c d x) pk w dummy δ (fun u _ => individualPrivate m c d δ loc x pk u) ok)

theorem setupExact (ok : (m.request x).Valid pk w)
    (loc : ∀ i, (d i).proof.Private 0) :
    distance ((protocol m c d dummy).honest () (x,pk) ⟨x,w⟩)
      ((protocol m c d dummy).fake () (x,pk)) =
        setupLoss (m.request x) c w dummy := by
  refine le_antisymm ?_ (setupLower m c d dummy x pk w)
  have H := setupUpper m c d dummy x pk w ok (fun _ => 0) loc
  rwa [Finset.sum_const_zero,zero_add] at H

/-- Only need to hide vectors used in true statements relative to
the dummy vector used by this simulator. -/
def HidesAdmitted (η : ℝ≥0∞) : Prop :=
  ∀ x pk w, (m.request x).Valid pk w → setupLoss (m.request x) c w dummy ≤ η

theorem necessary (η : ℝ≥0∞) (close : (protocol m c d dummy).Private η) :
    HidesAdmitted m c dummy η :=
  fun x pk w ok => (setupLower m c d dummy x pk w).trans
    (close () (x,pk) ⟨x,w⟩ ⟨w,rfl,ok⟩)

theorem sufficient (η : ℝ≥0∞) (hide : HidesAdmitted m c dummy η)
    (δ : Fin (P+1) → ℝ≥0∞) (loc : ∀ i, (d i).proof.Private (δ i)) :
    (protocol m c d dummy).Private ((∑ i, δ i) + η) := by
  rintro ⟨⟩ ⟨x,pk⟩ _ ⟨w,rfl,ok⟩
  exact (setupUpper m c d dummy x pk w ok δ loc).trans (add_le_add le_rfl (hide x pk w ok))

theorem private_iff (η : ℝ≥0∞) (loc : ∀ i, (d i).proof.Private 0) :
    (protocol m c d dummy).Private η ↔ HidesAdmitted m c dummy η := by
  refine ⟨necessary m c d dummy η,fun hide => ?_⟩
  have H := sufficient m c d dummy η hide (fun _ => 0) loc
  rwa [Finset.sum_const_zero,zero_add] at H

end Socket.Credential.Disclosure.Abstract.Selected.Side.Composite
