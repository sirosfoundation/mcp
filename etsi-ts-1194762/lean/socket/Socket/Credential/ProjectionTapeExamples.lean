-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.ProjectionTape

/-! # Testing when other public parameters can be reconstructed

We cover public randomness, a setup with a public inverse, and an
arbitrary extra independent private draw. Conversely, an exact
reconstruction kernel must always explain the actual published setup.
No run time or efficient inversion is inferred from these statements. -/

namespace Socket.Credential.Independent

open OracleComp OracleSpec ENNReal

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {n : ℕ} {S : Fin n → Type} {U T V : Type}
    {params : U → (j : Fin n) → ProbComp (S j)} {i : Fin n}

namespace SetupTape

/-- A public inverse of the setup sampler suffices. -/
def invertible (coins : ProbComp T) (gen : U → T → Parameters S)
    (inv : U → Parameters S → T)
    (left : ∀ u t, inv u (gen u t) = t)
    (ok : ∀ u, gen u <$> coins =ᵈ packages (params u)) :
    SetupTape params T where
  coins := coins
  generate := gen
  recover u s := pure (inv u s)
  joint u := by
    have H := (ok u).symm.map (fun v => (v,inv u v))
    simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind,left] at H
    simpa only [map_eq_bind_pure_comp,Function.comp_def,pure_bind] using H

/-- A public random string per component. The component distributions
may differ. The auxiliary tape of a projection also contains a fresh
unused string for its challenged component. -/
def transparent (U : Type) (q : ∀ j, ProbComp (S j)) :
    SetupTape (fun _ : U => q) (Parameters S) :=
  invertible (packages q) (fun _ => id) (fun _ => id)
    (fun _ _ => rfl) (by intro u; rw [id_map])

/-- An independent sampler may have unused private coins.
The reconstruction kernel samples those independently. -/
def pad (p : SetupTape params T) (extra : ProbComp V) : SetupTape params (T × V) where
  coins := do
    let t ← p.coins
    Prod.mk t <$> extra
  generate u t := p.generate u t.1
  recover u s := do
    let t ← p.recover u s
    Prod.mk t <$> extra
  joint u := by
    have H := (p.joint u).bind_left
      (fun z => (fun v => (z.1,z.2,v)) <$> extra)
    simp only [map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind] at *
    exact H

theorem explains (p : SetupTape params T) (u : U) (s : Parameters S)
    (hs : s ∈ support (packages (params u))) (t : T) (ht : t ∈ support (p.recover u s)) :
    p.generate u t = s ∧ t ∈ support p.coins := by
  let event := fun z : Parameters S × T => p.generate u z.2 = z.1 ∧ z.2 ∈ support p.coins
  have E := (p.joint u).prEvent_eq event
  rw [prEvent_map,prEvent_eq_one_iff _ (fun t => event (p.generate u t,t)) |>.mpr
    (fun t h => ⟨rfl,h⟩)] at E
  refine (prEvent_eq_one_iff _ event).mp E (s,t) ?_
  exact (mem_support_bind_iff _ _ _).mpr ⟨s,hs,by rw [support_map]; exact ⟨t,ht,rfl⟩⟩

end SetupTape

/-- Only the other coordinates have to be explained. This result
does not require or imply recovery of a challenged trapdoor. -/
theorem ProjectionTape.explains (p : ProjectionTape params i T) (u : U) (law : p.Exact u)
    (s : Parameters S) (hs : s ∈ support (packages (params u)))
    (t : T) (ht : t ∈ support (p.recover u s)) :
    p.install u (s i) t = s ∧ t ∈ support p.coins := by
  let event := fun z : Parameters S × T => p.install u (z.1 i) z.2 = z.1 ∧ z.2 ∈ support p.coins
  have E : Pr{let z ← p.reconstructed u}[event z] = 1 := by
    rw [law.prEvent_eq,prEvent_eq_one_iff]
    intro z hz
    obtain ⟨a,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨v,hv,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    simp only [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact ⟨by simp [p.given],hv⟩
  refine (prEvent_eq_one_iff _ event).mp E (s,t) ?_
  exact (mem_support_bind_iff _ _ _).mpr
    ⟨s,hs,(mem_support_bind_iff _ _ _).mpr ⟨t,ht,by simp⟩⟩

end Socket.Credential.Independent
