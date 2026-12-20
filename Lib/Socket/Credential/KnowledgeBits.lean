-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.LocalChallenge
import Socket.Credential.AdaptiveSession

/-! # Recovering the random bits of a projected prover

A local reader may require the literal bit tape used by its prover.
If public reconstruction has the right joint law of structured input
and bits, the resulting error is unchanged. For approximation, charge
the statistical discrepancy of those two joint distributions. -/

namespace Socket.Credential.Individual.BitTape

open Independent OracleComp OracleSpec ENNReal MeasureTheory

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Bits (n : ℕ) := Fin n → Bool

variable {S X Y W T : Type}
    (f : Task Unit S X Y W) (b : Prover Unit S X Y T)

structure Code (T : Type) where
  length : ℕ
  encode : Bits length → T
  restore : T → ProbComp (Bits length)

variable (k : Code T)

def generated := (fun z => (k.encode z,z)) <$> ($ᵗ Bits k.length : ProbComp _)

def rebuilt (p : ProbComp T) : ProbComp (T × Bits k.length) := do
  let t ← p
  Prod.mk t <$> k.restore t

noncomputable def fee (p : ProbComp T) := distance (rebuilt k p) (generated k)

theorem exact_fee (p : ProbComp T) (h : rebuilt k p =ᵈ generated k) :
    fee k p = 0 := by
  let : MeasurableSpace (T × Bits k.length) := ⊤
  exact (measureETVDist_eq_zero_iff _ _).mpr h.evalDist_eq

def bits : Prover Unit S X Y (Bits k.length) where
  coins := $ᵗ Bits k.length
  choose _ s t := b.choose () s (k.encode t)

variable (e : Extractor Unit S (Bits k.length) W)

def read : Extractor Unit S T W :=
  fun _ s t => k.restore t >>= e () s

abbrev Result (S T W : Type) := Unit × S × T × Option W

def project (z : Result S (Bits k.length) W) : Result S T W :=
  ((),z.2.1,k.encode z.2.2.1,z.2.2.2)

def finish (s : S) (v : T × Bits k.length) : ProbComp (Result S T W) :=
  (fun w => ((),s,v.1,w)) <$> e () s v.2

theorem distribute :
    f.trial (pure ()) b (read k e) =
      (do let s ← f.setup ()
          rebuilt k b.coins >>= finish k e s) := by
  simp only [Task.trial,pure_bind,read,rebuilt,finish,bind_assoc,
    map_eq_bind_pure_comp,Function.comp_def]

theorem reduce :
    project k <$> f.trial (pure ()) (bits b k) e =
      (do let s ← f.setup ()
          generated k >>= finish k e s) := by
  simp only [Task.trial,pure_bind,generated,bits,project,finish,bind_assoc,
    map_eq_bind_pure_comp,Function.comp_def]

theorem distance_le :
    distance (f.trial (pure ()) b (read k e))
      (project k <$> f.trial (pure ()) (bits b k) e) ≤ fee k b.coins := by
  rw [distribute,reduce]
  have h := distance_bind (f.setup ()) (f.setup ())
    (fun s => rebuilt k b.coins >>= finish k e s)
    (fun s => generated k >>= finish k e s)
    (le_of_eq (distance_self _))
    (fun s => Session.postprocess _ _ (finish k e s))
  rwa [zero_add] at h

theorem error :
    f.error (pure ()) b (read k e) ≤
      f.error (pure ()) (bits b k) e + fee k b.coins := by
  let : MeasurableSpace (Result S T W) := ⊤
  let a := f.trial (pure ()) b (read k e)
  let a' := project k <$> f.trial (pure ()) (bits b k) e
  have H := (measure_absDiff_apply_le_measureETVDist a a'
    (s := {v | f.bad b v}) MeasurableSet.of_discrete).trans (distance_le f b k e)
  rw [← prEvent_eq_evalDist_of_discrete a (f.bad b),
    ← prEvent_eq_evalDist_of_discrete a' (f.bad b)] at H
  have h := (ENNReal.absDiff_le_iff.mp H).1
  unfold a' at h
  rw [prEvent_map] at h
  exact h

end Socket.Credential.Individual.BitTape
