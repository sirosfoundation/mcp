-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpShowSingle
import Socket.Credential.ExposureService

/-! The holder and validity challenges and DATE can write before a failed PM step. Count all four potential updates. -/

namespace DeviceBinding.SharpVec.WithPm.Exposure
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online
set_option exponentiation.threshold 1024
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

open Show SignatureRetry DeviceBinding.DatePm
variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    [DecidableEq (Address L N D)]

variable (x : BLSScalar) (w : Honest.Credential L)

theorem growth :
    Socket.Credential.Exposure.Growth
      (Socket.Credential.Exposure.serve (actual p hash pm cyclic x w)) 4 := by
  apply Socket.Credential.Exposure.grow
  intro i t n sz z hz
  obtain ⟨old,len,cov⟩ := sz
  rw [actual,observed,support_map] at hz
  obtain ⟨v,hv,rfl⟩ := hz
  rw [support_map] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  change CacheSize (cache u) (n+4)
  simp only [display,mem_support_bind_iff] at hu
  obtain ⟨r,_,y,hy,hu⟩ := hu
  let σ := fun j => t (Sum.inr j)
  let τ := fun j => t (Sum.inl j)
  let q := queries p i hash cyclic w r
  have away := (read_support p i hash cyclic w r σ hy).2.1
  have bound (z : Last.Result k) (b : ByteArray)
      (free : ∀ j, j ≠ b → z.2 j = τ j) :
      CacheSize (cache ((prepared p i hash w r,y),z)) (n+4) := by
    refine ⟨Sum.inl b :: Sum.inr (q 0) :: Sum.inr (q 1) :: Sum.inr (q 2) :: old,
      by simp only [List.length_cons]; omega,?_⟩
    intro j h
    by_contra hn
    simp only [List.mem_cons,not_or] at hn
    apply hn.2.2.2.2
    apply cov
    cases j with
    | inl a =>
      change (z.2 a).isSome = true at h
      rwa [free a (fun eq => hn.1 (by rw [eq]))] at h
    | inr a =>
      change (y.2 a).isSome = true at h
      rwa [away a (fun eq => hn.2.1 (by rw [eq]))
        (fun eq => hn.2.2.1 (by rw [eq])) (fun eq => hn.2.2.2.1 (by rw [eq]))] at h
  unfold next at hu
  split at hu
  · rw [support_map] at hu
    obtain ⟨z,hz,rfl⟩ := hu
    rw [Last.real,mem_support_bind_iff] at hz
    obtain ⟨m,_,hz⟩ := hz
    exact bound z _ (Last.support_step pm _ _ τ _ m hz).2.1
  · rw [support_pure,Set.mem_singleton_iff] at hu
    subst u
    exact bound (none,τ) .empty (fun _ _ => rfl)

end DeviceBinding.SharpVec.WithPm.Exposure
