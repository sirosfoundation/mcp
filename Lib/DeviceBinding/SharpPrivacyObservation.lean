-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyPrior

/-! A single public simulation after previous logical reads. All
observations include the preparation, packet (or absence), final cache,
and keyed decision (or absence). No prior lookup is treated as fresh.
For either security comparison use one payment for an actual hit. -/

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
    (x : BLSScalar) [DecidableEq Address] (start : Honest.Table)

noncomputable def priorFull : ProbComp Full :=
  reported <$> afterPrior p d n hash cyclic start

noncomputable def observed : ProbComp Full :=
  scored p d n hash x <$> withFront p d n hash cyclic w start

omit [DecidableEq Address] in
theorem report_distance (a b : ProbComp Observation) :
    tv (reported <$> a) (reported <$> b) = tv a b := by
  refine le_antisymm (Independent.distance_map reported a b) ?_
  have h := Independent.distance_map Prod.fst (reported <$> a) (reported <$> b)
  rw [Functor.map_map,Functor.map_map] at h
  change Independent.distance (id <$> a) (id <$> b) ≤ _ at h
  rw [id_map,id_map] at h
  exact h

theorem prior_full_cost (ok : Honest.Ready p d w x) :
    tv (observed p d n hash cyclic w x start) (priorFull p d n hash cyclic start) =
      Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] := by
  rw [observed,priorFull,report_law p d n hash cyclic w x start ok,report_distance]
  exact exact_prior p d n hash cyclic w start ok.issued ok.lower ok.upper

theorem prior_full_two_cost (other : Credential) (ok : Honest.Ready p d w x)
    (ok' : Honest.Ready p d other x) :
    tv (observed p d n hash cyclic w x start) (observed p d n hash cyclic other x start) ≤
      Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] := by
  unfold observed
  rw [report_law p d n hash cyclic w x start ok,report_law p d n hash cyclic other x start ok',
    report_distance]
  exact prior_two_cost p d n hash cyclic w start other
    ok.issued ok.lower ok.upper ok'.issued ok'.lower ok'.upper

theorem prior_full (ok : Honest.Ready p d w x) {prior : Finset Address}
    (h : Covers p d n hash start prior) :
    tv (observed p d n hash cyclic w x start) (priorFull p d n hash cyclic start) ≤
      (prior.card : ℝ≥0∞) / blsOrder :=
  (prior_full_cost p d n hash cyclic w x start ok).trans_le
    (hit_le p d n hash cyclic w start h)

theorem prior_full_two (other : Credential) (ok : Honest.Ready p d w x)
    (ok' : Honest.Ready p d other x) {prior : Finset Address}
    (h : Covers p d n hash start prior) :
    tv (observed p d n hash cyclic w x start) (observed p d n hash cyclic other x start) ≤
      (prior.card : ℝ≥0∞) / blsOrder :=
  (prior_full_two_cost p d n hash cyclic w x start other ok ok').trans
    (hit_le p d n hash cyclic w start h)

theorem prior_distinct (ok : Honest.Ready p d w x) {points : Finset BlsG1}
    (h : PointCover p d n hash start points) :
    tv (observed p d n hash cyclic w x start) (priorFull p d n hash cyclic start) ≤
      (points.card : ℝ≥0∞) / blsOrder :=
  (prior_full_cost p d n hash cyclic w x start ok).trans_le
    (points_hit_le p d n hash cyclic w start h)

theorem prior_distinct_two (other : Credential) (ok : Honest.Ready p d w x)
    (ok' : Honest.Ready p d other x) {points : Finset BlsG1}
    (h : PointCover p d n hash start points) :
    tv (observed p d n hash cyclic w x start) (observed p d n hash cyclic other x start) ≤
      (points.card : ℝ≥0∞) / blsOrder :=
  (prior_full_two_cost p d n hash cyclic w x start other ok ok').trans
    (points_hit_le p d n hash cyclic w start h)

end DeviceBinding.SharpDate.Privacy
