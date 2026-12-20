-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PublicHiding

/-! # Holding some commitment openings fixed while hiding the rest

Two vectors agree on all retained coordinates. Under independent
commitment randomness their full vectors of commitments have the
same law even with those retained randomizers visible. Other
randomizers are replaced by an arbitrary marker. This projection
is used only in the proof. -/

namespace Socket.Credential.Disclosure.Abstract.Commitment

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {F R U G : Type} {N : ℕ}
    (c : Commitment F R U G)
    (keep : Fin N → Bool) (pad : R) (u : U)

def mark (j : Fin N) (m : F) (r : R) : G × R :=
  (c.apply u m r,if keep j then r else pad)

def record (m : Fin N → F) (r : Fin N → R) : Fin N → G × R :=
  fun j => mark c keep pad u j (m j) (r j)

theorem marked (hide : c.PublicHiding) (hu : u ∈ support c.setup)
    (j : Fin N) (a b : F) (agree : keep j = true → a = b) :
    mark c keep pad u j a <$> c.coins u =ᵈ mark c keep pad u j b <$> c.coins u := by
  by_cases same : keep j = true
  · rw [agree same]
  have H := (public_dummy c hide b u hu a).map (fun v => (v,pad))
  unfold mark
  simp only [same]
  simp only [withDummy,Functor.map_map] at H
  exact H

theorem retained (hide : c.PublicHiding) (hu : u ∈ support c.setup)
    (a b : Fin N → F) (agree : ∀ j, keep j = true → a j = b j) :
    record c keep pad u a <$> c.tape N u =ᵈ record c keep pad u b <$> c.tape N u := by
  let laws := fun m : Fin N → F => fun j => mark c keep pad u j (m j) <$> c.coins u
  have E : ∀ j, distance (laws a j) (laws b j) ≤ 0 := by
    intro j
    let : MeasurableSpace (G × R) := ⊤
    exact le_of_eq ((measureETVDist_eq_zero_iff _ _).mpr
      (marked c keep pad u hide hu j (a j) (b j) (agree j)).evalDist_eq)
  have D := packages_distance (Y := fun _ => G × R) (laws a) (laws b) (fun _ => 0) E
  rw [Finset.sum_const_zero] at D
  let : MeasurableSpace (Fin N → G × R) := ⊤
  have H := (measureETVDist_eq_zero_iff _ _).mp (le_antisymm D zero_le)
  unfold record tape
  rw [product_map (fun j => mark c keep pad u j (a j)),
    product_map (fun j => mark c keep pad u j (b j))]
  intro p
  rw [prEvent_eq_evalDist_of_discrete,prEvent_eq_evalDist_of_discrete]
  exact congrArg (fun z => z {x | p x}) H

end Socket.Credential.Disclosure.Abstract.Commitment
