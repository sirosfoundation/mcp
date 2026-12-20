-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpVecFresh
import DeviceBinding.SharpVecSupport

/-! The observation includes all public points, disclosures and the
digest even on a wallet stop, the optional released packet, the full
final cache, and the decision made by the keyed verifier if invoked.
The public simulation input includes the actual revealed projection. -/

namespace DeviceBinding.SharpVec.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192

abbrev Observation (L N D : ℕ) := Front L N D × Honest.Result L N D
abbrev Full (L N D : ℕ) := Observation L N D × Option Bool

variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (x : BLSScalar)
    [DecidableEq (Address L N D)] (start : Honest.Table L N D)

def scored (z : Observation L N D) : Full L N D :=
  (z,z.2.1.map (verify p n hash (Honest.total z.2.2) x))

def reported (z : Observation L N D) : Full L N D :=
  (z,z.2.1.map (fun _ => true))

noncomputable def withFront : ProbComp (Observation L N D) := do
  let r ← Honest.draws p
  let y ← Honest.readPacket p n hash cyclic w start r
  pure (Honest.prepared p n hash w r,y)

noncomputable def observed : ProbComp (Full L N D) :=
  scored p n hash x <$> withFront p n hash cyclic w start

theorem forget :
    Prod.snd <$> withFront p n hash cyclic w start =
      Honest.threeRead p n hash cyclic w start := by
  simp only [withFront,Honest.threeRead,map_bind,map_pure,bind_pure]

theorem score_release (ok : Honest.Ready p w x) {z : Observation L N D}
    (h : z ∈ support (withFront p n hash cyclic w start)) :
    scored p n hash x z = reported z := by
  simp only [withFront,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨r,_,y,hy,rfl⟩ := h
  by_cases pass : Honest.keep p w r.t r.rho = true
  · obtain ⟨o,ho,_,acc⟩ :=
      (Honest.succeeds_iff p n hash cyclic w x r start ok hy).mpr pass
    simp only [scored,reported,ho,Option.map_some,acc _ (Honest.total_extends y.2)]
  · have abort := (Honest.read_support p n hash cyclic w r start hy).2.2
    rw [ite_eq_right pass] at abort
    subst y
    rfl

theorem report_law (ok : Honest.Ready p w x) :
    observed p n hash cyclic w x start = reported <$> withFront p n hash cyclic w start := by
  rw [observed,map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support _ fun z hz =>
    congrArg pure (score_release p n hash cyclic w x start ok hz)

def visibleAt (seen : Fin D → BLSScalar) (v : Points BlsG1 N) : ProbComp (Observation L N D) :=
  Prod.mk (front p n hash v seen) <$> release p n hash cyclic start seen v

noncomputable def simulateFront (seen : Fin D → BLSScalar) : ProbComp (Observation L N D) :=
  samplePoints p.bases p.issuer N >>= visibleAt p n hash cyclic start seen

noncomputable def simulateFull (seen : Fin D → BLSScalar) : ProbComp (Full L N D) :=
  reported <$> simulateFront p n hash cyclic start seen

theorem withFront_law (ok : Honest.Ready p w x) (clear : Clear p n hash cyclic w start) :
    withFront p n hash cyclic w start =ᵈ simulateFront p n hash cyclic start (revealed p w) := by
  refine EvalDistEq.trans ?_ (points_law p w x cyclic ok.setup.key ok.setup.issuerBase ok.issued
    (visibleAt p n hash cyclic start (revealed p w)))
  simp only [withFront,Honest.draws,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun rho => EvalDistEq.bind_right _ fun shift =>
    EvalDistEq.bind_right _ fun r₁ => EvalDistEq.bind_right _ fun r₂ => ?_
  let v := Honest.walletPoints p.bases p.layout w (blank shift r₁ r₂) rho
  refine EvalDistEq.trans ?_ ((release_law p n hash cyclic w rho shift r₁ r₂ start
    clear ok.lower ok.upper).map (Prod.mk (front p n hash v (revealed p w))))
  simp only [masks,map_bind,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun mask => EvalDistEq.bind_right _ fun h =>
    EvalDistEq.bind_right _ fun t => ?_
  rw [← map_eq_pure_bind]
  exact EvalDistEq.rfl

theorem clear_scored (ok : Honest.Ready p w x) (clear : Clear p n hash cyclic w start) :
    observed p n hash cyclic w x start =ᵈ simulateFull p n hash cyclic start (revealed p w) := by
  rw [report_law p n hash cyclic w x start ok]
  exact (withFront_law p n hash cyclic w x start ok clear).map reported

local notation "E" => (fun _ : Address L N D => (none : Option FieldWord))

theorem full_privacy (ok : Honest.Ready p w x) :
    observed p n hash cyclic w x E =ᵈ simulateFull p n hash cyclic E (revealed p w) :=
  clear_scored p n hash cyclic w x E ok (fun _ _ _ => rfl)

theorem empty_two (other : Honest.Credential L) (ok : Honest.Ready p w x)
    (ok' : Honest.Ready p other x) (same : revealed p w = revealed p other) :
    observed p n hash cyclic w x E =ᵈ observed p n hash cyclic other x E := by
  refine (full_privacy p n hash cyclic w x ok).trans ?_
  rw [same]
  exact (full_privacy p n hash cyclic other x ok').symm

end DeviceBinding.SharpVec.Privacy
