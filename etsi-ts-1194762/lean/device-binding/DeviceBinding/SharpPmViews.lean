-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmDisplay

/-! The two real wallets may use different legitimate openings. A
noncomputable intermediate witness below is used only to compare their
laws. The separate public simulator never uses this choice. -/

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open DatePm
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)
local notation "G" => p.bases.pg
local notation "F" => (prepared p n hash w r)
local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "Y" => Privacy.Observation L N D
local notation "Z" => Record L N D k

variable (x : BLSScalar)
local notation "ny" => (nym p pm w)
local notation "E" => (display p n hash pm cyclic w σ τ)

noncomputable def common (s : PolynomialPseudonymPortStatement k) :
    ProbComp (Last.Result k) := by
  classical
  exact if h : ∃ t, Pseudonym.ValidWitness G (pm.native s) t then
    Last.real pm G s τ h.choose else pure (none,τ)

theorem comparison (ok : Valid p pm w x) :
    E =ᵈ (Privacy.withFront p n hash cyclic w σ >>= append n pm τ ny (common p pm τ)) := by
  apply append_law
  intro t
  have hw := witness p n hash pm w t ok
  have h : ∃ u, Pseudonym.ValidWitness G (pm.native (statement p n hash pm w t)) u := ⟨_,hw⟩
  rw [common,dite_eq_left h]
  exact Last.two pm G _ τ _ _ hw h.choose_spec

theorem equal (other : Honest.Credential L) (ok : Valid p pm w x)
    (ok' : Valid p pm other x) (seen : Privacy.revealed p w = Privacy.revealed p other)
    (same : ny = nym p pm other) :
    E =ᵈ display p n hash pm cyclic other σ τ := by
  have h := (Privacy.full_two p n hash cyclic σ w x other ok.original ok'.original seen).map
    Prod.fst
  have e : Privacy.withFront p n hash cyclic w σ =ᵈ
      Privacy.withFront p n hash cyclic other σ := by
    simp only [Privacy.observed,Functor.map_map] at h
    change (id <$> Privacy.withFront p n hash cyclic w σ) =ᵈ
      (id <$> Privacy.withFront p n hash cyclic other σ) at h
    simpa only [id_map] using h
  refine (comparison p n hash pm cyclic w σ τ x ok).trans ?_
  rw [same]
  exact (e.bind_left _).trans (comparison p n hash pm cyclic other σ τ x ok').symm

noncomputable def simulator (seen : Fin D → BLSScalar) (name : BlsG1) : ProbComp Z :=
  Privacy.simulateFront p n hash cyclic σ seen >>= append n pm τ name
    (fun s => Last.simulate pm G s τ)

theorem clear (ok : Valid p pm w x) (fresh : Privacy.Clear p n hash cyclic w σ)
    (freshPm : ∀ f : Front L N D, ∀ t, τ (pm.payload (nativeAt n pm ny f) t) = none) :
    E =ᵈ simulator p n hash pm cyclic σ τ (Privacy.revealed p w) ny := by
  refine (append_law p n hash pm cyclic w σ τ (fun s => Last.simulate pm G s τ)
    (fun t => Last.clear _ _ _ _ _ (witness p n hash pm w t ok)
      (freshPm (prepared p n hash w t)))).trans ?_
  exact (Privacy.withFront_law p n hash cyclic w x σ ok.original fresh).bind_left _

end DeviceBinding.SharpVec.WithPm.Show
