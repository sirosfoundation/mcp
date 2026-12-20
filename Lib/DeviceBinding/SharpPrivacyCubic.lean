-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyUnique
import DeviceBinding.SharpPrivacyObservation

/-! Cubic single-presentation bound for a fixed prior cache. Each
covered prior address pays at most 1/r³ for the actual uniform wallet
tapes. Coverage extends to every possible DATE first message with the
recomputed digest and a nonzero commitment, regardless of earlier replies.
This is a bound on these logical addresses, not a physical hash estimate. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)

theorem fixed_address (nz : p.holderBase ≠ 0) (a : Address) :
    Pr{let r ← Honest.draws d}[∃ i, Honest.queries p d n hash cyclic w r i = a] ≤
      ((blsOrder : ℝ≥0∞) ^ 3)⁻¹ := by
  apply one_offset
  rintro r u v ⟨i,hi⟩ ⟨j,hj⟩
  exact offset_unique p d n hash cyclic w nz r u v (hi.trans hj.symm)

variable (start : Honest.Table) {prior : Finset Address}

theorem cubic_hit (nz : p.holderBase ≠ 0) (h : Covers p d n hash start prior) :
    Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] ≤
      (prior.card : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3 := by
  rw [div_eq_mul_inv]
  refine (prEvent_mono (Honest.draws d) _ (fun r => ∃ a ∈ prior,
    ∃ i, Honest.queries p d n hash cyclic w r i = a) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _
      (fun a _ => fixed_address p d n hash cyclic w nz a))
  rintro r ⟨pass,i,hi⟩
  exact ⟨_,h _ (of_decide_eq_true pass).2 _ (names_query p d n hash cyclic w r i) hi,i,rfl⟩

theorem covers_all (h : ∀ a, (start a).isSome → a ∈ prior) :
    Covers p d n hash start prior := fun _ _ a _ => h a

variable (x : BLSScalar) [DecidableEq Address]

theorem cubic_prior (ok : Honest.Ready p d w x) (h : Covers p d n hash start prior) :
    tv (observed p d n hash cyclic w x start) (priorFull p d n hash cyclic start) ≤
      (prior.card : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3 :=
  (prior_full_cost p d n hash cyclic w x start ok).trans_le
    (cubic_hit p d n hash cyclic w start ok.issued.holderBase h)

theorem cubic_two (other : Credential) (ok : Honest.Ready p d w x)
    (ok' : Honest.Ready p d other x) (h : Covers p d n hash start prior) :
    tv (observed p d n hash cyclic w x start) (observed p d n hash cyclic other x start) ≤
      (prior.card : ℝ≥0∞) / (blsOrder : ℝ≥0∞) ^ 3 :=
  (prior_full_two_cost p d n hash cyclic w x start other ok ok').trans
    (cubic_hit p d n hash cyclic w start ok.issued.holderBase h)

end DeviceBinding.SharpDate.Privacy
