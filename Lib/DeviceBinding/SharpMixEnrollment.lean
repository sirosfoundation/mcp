-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpMixController

/-! Fresh enrollment publishes the requested holder point in either outcome. Repeated identifiers draw no new key. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)

variable [DecidableEq (Address L N D)] {n : ℕ} {S : Type} (t : Memory n S)
    (i : Fin n) (m : Fin L → Raw)
theorem seen (u : BLSScalarˣ) (old : t.privateKeys i = some u) :
    prepare p pm pol t (.reserve i m) = pure (.reserve i (u.val,u.val • p.bases.holderBase,m),t) := by
  rw [prepare,old]

theorem publicPoint (empty : t.privateKeys i = none) {z}
    (h : z ∈ support (prepare p pm pol t (.reserve i m))) :
    ∃ u : BLSScalarˣ, z.1 = .reserve i (u.val,u.val • p.bases.holderBase,m) ∧
      z.2.privateKeys i = some u ∧
      (∀ j, j ≠ i → z.2.privateKeys j = t.privateKeys j) ∧
      (∀ b, observe p pm pol z.2 (.registered b) = .registered (u.val • p.bases.holderBase) b) ∧
      (∀ r, observe p pm pol z.2 (.secret r) = .secret u.val r) := by
  rw [fresh p pm pol t i m empty,mem_support_bind_iff] at h
  obtain ⟨u,_,h⟩ := h
  rw [support_pure,Set.mem_singleton_iff] at h
  subst z
  exact ⟨u,rfl,by simp,fun _ hj => Function.update_of_ne hj _ _,
    fun _ => by simp [observe],fun _ => by simp [observe]⟩

end DeviceBinding.SharpVec.WithPm.Mixed
