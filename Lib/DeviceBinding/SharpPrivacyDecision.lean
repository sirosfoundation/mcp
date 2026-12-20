-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyWallet
import DeviceBinding.SharpHonestSupport

/-! A designated verifier can run the exact keyed check on the three
retained rows. On honest support the decision is true on release and
absent on rejection, so simulating this observation needs no issuer secret.
This statement does not turn the keyed check into public verification. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)
    (x : BLSScalar)

abbrev Full := Observation × Option Bool

def scored (z : Observation) : Full :=
  (z,z.2.1.map (verify p d n hash (Honest.total z.2.2) x))

def reported (z : Observation) : Full :=
  (z,z.2.1.map (fun _ => true))

theorem keys_agree (o : Packet) :
    keys p d n hash o = Honest.readQueries p d n hash o := rfl

variable [DecidableEq Address] (start : Honest.Table)

theorem score_release (ok : Honest.Ready p d w x) {z : Observation}
    (h : z ∈ support (withFront p d n hash cyclic w start)) :
    scored p d n hash x z = reported z := by
  simp only [withFront,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨r,_,y,hy,rfl⟩ := h
  by_cases pass : Honest.keep p w r.t r.rho = true
  · obtain ⟨o,ho,_,acc⟩ :=
      (Honest.succeeds_iff p d n hash cyclic w x r start ok hy).mpr pass
    simp only [scored,reported,ho,Option.map_some,acc _ (Honest.total_extends y.2)]
  · have abort := (Honest.read_support p d n hash cyclic w r start hy).2.2
    rw [ite_eq_right pass] at abort
    subst y
    rfl

/-- This is equality on the actual adversary-independent wallet program.
The cache may even contain cells read on this run. -/
theorem report_law (ok : Honest.Ready p d w x) :
    scored p d n hash x <$> withFront p d n hash cyclic w start =
      reported <$> withFront p d n hash cyclic w start := by
  rw [map_eq_bind_pure_comp,map_eq_bind_pure_comp]
  exact bind_congr_of_forall_mem_support _ fun z hz =>
    congrArg pure (score_release p d n hash cyclic w x start ok hz)

noncomputable def simulateFull : ProbComp Full :=
  reported <$> simulateFront p d n hash cyclic start

theorem clear_scored (ok : Honest.Ready p d w x) (clear : Clear p d n hash cyclic w start) :
    scored p d n hash x <$> withFront p d n hash cyclic w start =ᵈ
      simulateFull p d n hash cyclic start := by
  rw [report_law p d n hash cyclic w x start ok]
  exact (withFront_law p d n hash cyclic w start
    ok.issued ok.lower ok.upper clear).map reported

/-- Joint public simulation includes all points and the digest on failure,
the actual issued holder's packet on release, the full cache either way,
and the actual decision of the keyed verifier when invoked. -/
theorem full_privacy (ok : Honest.Ready p d w x) :
    scored p d n hash x <$> withFront p d n hash cyclic w (fun _ => none) =ᵈ
      simulateFull p d n hash cyclic (fun _ => none) :=
  clear_scored p d n hash cyclic w x _ ok (empty_clear p d n hash cyclic w)

theorem full_two (other : Credential) (ok : Honest.Ready p d w x)
    (ok' : Honest.Ready p d other x) :
    scored p d n hash x <$> withFront p d n hash cyclic w (fun _ => none) =ᵈ
      scored p d n hash x <$> withFront p d n hash cyclic other (fun _ => none) :=
  (full_privacy p d n hash cyclic w x ok).trans
    (full_privacy p d n hash cyclic other x ok').symm

end DeviceBinding.SharpDate.Privacy
