-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMergePublic

/-! Every public merge retains all earlier replies, even on a collision. The two snapshots returned by the one-pass program agree. -/

namespace DeviceBinding.SharpVec.WithPm.OnePass
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Show DeviceBinding.DatePm
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (i : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p)
variable [DecidableEq (Address L N D)] (t : Exposure.Tbl L N D)
local notation "T" => (fun j => t (Sum.inr j))
local notation "U" => (fun j => t (Sum.inl j))

theorem first_keeps (σ : Honest.Table L N D) (y : Honest.Result L N D) :
    OracleObservation.Extends (firstThree p i hash σ y).2 σ := by
  intro u v hu
  rcases y with ⟨_|o,t'⟩
  · exact hu
  · simp only [firstThree]
    split
    · exact hu
    next free =>
      let q := readQueries p i hash o
      have neq (j : Fin 3) : u ≠ q j := by
        intro e
        apply free
        rw [e] at hu
        fin_cases j <;> simp [priorThree,q] at hu ⊢ <;> simp [hu]
      dsimp only [q] at neq
      simp only [applyThree,Function.update_of_ne (neq 2),Function.update_of_ne (neq 1),
        Function.update_of_ne (neq 0)]
      exact hu

omit [DecidableEq (Address L N D)] in
theorem last_keeps (s : PolynomialPseudonymPortStatement k) (τ : Last.Table) (y : Last.Result k) :
    OracleObservation.Extends (last pm p.bases.pg s τ y).2 τ := by
  intro u v hu
  rcases y with ⟨_|o,t'⟩
  · exact hu
  · simp only [last]
    split
    · exact hu
    next free =>
      have ne : u ≠ pm.payload s ((pm.fs p.bases.pg).firstMsg s o) := by
        intro e
        apply free
        rw [← e,hu]
        rfl
      exact (Function.update_of_ne ne _ _).trans hu

theorem keeps (name : BlsG1) (z : Show.Record L N D k) :
    OracleObservation.Extends (cache (restore p i hash pm T U name z)) t := by
  intro j v hj
  cases j with
  | inr a => exact first_keeps p i hash T z.1.2 a v hj
  | inl a =>
    simp only [restore,combine,cache,Sum.elim_inl]
    split
    · exact last_keeps p pm _ U _ a v hj
    · exact hj

theorem snapshots (seen : Fin D → BLSScalar) (name : BlsG1)
    {z} (hz : z ∈ support (simulate p i hash pm cyclic t seen name)) :
    z.1.2 = z.2.2 ∧ OracleObservation.Extends z.2.2 t := by
  rw [simulate,support_map] at hz
  obtain ⟨b,hb,rfl⟩ := hz
  rw [support_map] at hb
  obtain ⟨a,_,rfl⟩ := hb
  exact ⟨rfl,keeps p i hash pm t name a⟩

end DeviceBinding.SharpVec.WithPm.OnePass
