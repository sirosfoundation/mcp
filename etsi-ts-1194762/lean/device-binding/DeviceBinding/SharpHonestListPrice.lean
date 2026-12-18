-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpCachePrice
import DeviceBinding.SharpPrefixMatch

/-! The cache priced by the recorded trial is precisely the one
produced by the public list of lookups. Neither bound requires successful
issuance or a premise about the pre-nonce client's returned history. -/

namespace DeviceBinding.SharpDate.Profile.Lookups
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Honest Honest.Online Privacy.Sampled OracleComp OracleSpec Keyed.Sample.Recorded

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {Raw : Type} [DecidableEq Address] (R : Registration Raw) (r : Rules)
    (i : Inputs Raw) (path : ListAt)
    (prover : Parameters → State → Replay.Nonce32 → Replay.Prover) (m : ℕ)

local notation "V" => install r (client path i) prover

private theorem actual_reads (p : Parameters) (x : BLSScalar) (policy : Policy Raw)
    {z} (hz : z ∈ support (start p x policy (client path i))) :
    (z.1.1,z.2.1) ∈ support (read path p) := by
  rw [client,ReadList.start_law,mem_support_bind_iff] at hz
  obtain ⟨⟨ws,σ⟩,prior,h⟩ := hz
  rw [mem_support_bind_iff] at h
  obtain ⟨e,_,h⟩ := h
  rw [support_pure,Set.mem_singleton_iff] at h
  subst z
  exact prior

theorem cells (size : ∀ p, (path p).toFinset.card ≤ m) :
    Price R V m := by
  apply price_cells R V m (fun _ _ => Replay.nonce_inj)
  intro k z hz
  let p := R.parameters k
  have prior := actual_reads i path p k (R.policy p) hz
  exact ((supported path p prior).2.1 m).mpr (size p)

theorem nonces (cover : ∀ p, ∃ ns : Finset Replay.Nonce32, ns.card ≤ m ∧
    ∀ n o j, Replay.key p (r.range p) (Replay.nonce32 n) r.hash o j ∈ path p → n ∈ ns) :
    Price R V m := by
  apply price_nonces R V m
  intro k z hz
  let p := R.parameters k
  have prior := actual_reads i path p k (R.policy p) hz
  obtain ⟨ns,count,subset⟩ := cover p
  refine ⟨ns,count,?_⟩
  rintro n ⟨o,j,hit⟩
  exact subset n o j (((supported path p prior).2.2 _).mp hit)

end DeviceBinding.SharpDate.Profile.Lookups
