-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyTable

/-! One presentation, including both pre-read rejection and the final
logical cache. A stronger view also retains all five public points and
the digest on a failed draw. The same public simulation works for every
in-range held credential satisfying the issuer equation. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)
    [DecidableEq Address] (start : Honest.Table) {x : BLSScalar}

abbrev Observation := Front × Honest.Result

/-- An observer given the entire preparation, even on a failed draw. -/
noncomputable def withFront : ProbComp Observation := do
  let r ← Honest.draws d
  let v := walletPoints p n w r.t r.rho
  let y ← Honest.readPacket p d n hash cyclic w start r
  pure (front p d n hash v,y)

def visibleAt (v : Points) : ProbComp Observation :=
  (fun y => (front p d n hash v,y)) <$> release p d n hash cyclic start v

/-- Public generation of every retained field with no secret inputs.
The precondition for a prior cache is stated in withFront_law. -/
noncomputable def simulateFront : ProbComp Observation :=
  samplePoints p >>= visibleAt p d n hash cyclic start

noncomputable def simulator : ProbComp Honest.Result :=
  Prod.snd <$> simulateFront p d n hash cyclic start

theorem withFront_law (issued : Issued p w x) (lower : d.lo ≤ w.value.val)
    (upper : w.value.val ≤ d.hi) (clear : Clear p d n hash cyclic w start) :
    withFront p d n hash cyclic w start =ᵈ simulateFront p d n hash cyclic start := by
  refine EvalDistEq.trans ?_ (points_law p n w cyclic issued
    (visibleAt p d n hash cyclic start))
  simp only [withFront,Honest.draws,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right _ fun rho => ?_
  refine EvalDistEq.bind_right _ fun shift => ?_
  refine EvalDistEq.bind_right _ fun r₁ => ?_
  refine EvalDistEq.bind_right _ fun r₂ => ?_
  let v := walletPoints p n w (blank shift r₁ r₂) rho
  refine EvalDistEq.trans ?_ ((release_law p d n hash cyclic w start
    clear lower upper rho shift r₁ r₂).map (fun y => (front p d n hash v,y)))
  simp only [afterDraws,map_bind]
  refine EvalDistEq.bind_right _ fun mask => ?_
  refine EvalDistEq.bind_right _ fun h => ?_
  refine EvalDistEq.bind_right _ fun t => ?_
  rw [← map_eq_pure_bind]
  exact EvalDistEq.rfl

theorem forget :
    Prod.snd <$> withFront p d n hash cyclic w start =
      Honest.threeRead p d n hash cyclic w start := by
  simp only [withFront,Honest.threeRead,map_bind,map_pure,bind_pure]

theorem clear_privacy (issued : Issued p w x) (lower : d.lo ≤ w.value.val)
    (upper : w.value.val ≤ d.hi) (clear : Clear p d n hash cyclic w start) :
    Honest.threeRead p d n hash cyclic w start =ᵈ simulator p d n hash cyclic start := by
  rw [← forget]
  exact (withFront_law p d n hash cyclic w start issued lower upper clear).map Prod.snd

theorem privacy (issued : Issued p w x) (lower : d.lo ≤ w.value.val)
    (upper : w.value.val ≤ d.hi) :
    Honest.threeRead p d n hash cyclic w (fun _ => none) =ᵈ
      simulator p d n hash cyclic (fun _ => none) :=
  clear_privacy p d n hash cyclic w _ issued lower upper (empty_clear p d n hash cyclic w)

theorem twoCredentials (other : Credential) (issued : Issued p w x)
    (issued' : Issued p other x) (lower : d.lo ≤ w.value.val)
    (upper : w.value.val ≤ d.hi) (lo' : d.lo ≤ other.value.val) (hi' : other.value.val ≤ d.hi) :
    Honest.threeRead p d n hash cyclic w (fun _ => none) =ᵈ
      Honest.threeRead p d n hash cyclic other (fun _ => none) :=
  (privacy p d n hash cyclic w issued lower upper).trans
    (privacy p d n hash cyclic other issued' lo' hi').symm

end DeviceBinding.SharpDate.Privacy
