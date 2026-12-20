-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.TripleSwapPrior

namespace DeviceBinding.TripleProfile.Swap
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record Points VectorKey)
open BbsDatePm.Config (cache empty)
open Session.Replacement
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192

variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq (PSDatePm.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (τ : PTable GT)

/-- Only public installation data. The simulator obtains public keys
from the actual setup law, without an issued signature or BBS sample. -/
structure Public where
  keys : ProbComp VectorKey
  choose : VectorKey → Installed
  cyclic : ∀ k, Function.Bijective (fun r : BLSScalar => r • (choose k).pg.Y1)
  digestAt : BLSScalar → BlsG1 → Octets → PluginNonce → Points → BindingDigest

noncomputable def published : Public :=
  ⟨(DatePm.Ordered.ps p).toConfig.publicKeys, right p, fun _ => p.cyclic, digest p⟩

abbrev Trial (GT : Type) := PSDatePm.Config.Result GT 6 2 1 2 BLSScalar

noncomputable def save (C : Installed) (pk : VectorKey) (i : Nonce) (z : Trial GT) :
    ProbComp (PSObservation GT) := do
  let v := (z.1.map Prod.fst,z.2)
  let check ← TripleReplay.replay (C.setting e) v
  pure (pk,i,v,check)

noncomputable def simulated (pub : Public) (shown : BLSScalar) (ny : BlsG1)
    (pk : VectorKey) (i : Nonce) : ProbComp (Trial GT) := do
  let C := pub.choose pk
  let q := DateComparison.Six.pluginNonce i
  let z ← model C (pub.cyclic pk) q ny
  after C e (pub.digestAt shown ny C.context q) base.val τ
    ⟨pk,fun _ => shown,q,ny⟩ z

noncomputable def simulate (pub : Public) (shown : BLSScalar) (ny : BlsG1) :
    ProbComp (PSObservation GT) := do
  let pk ← pub.keys
  let i ← draw
  let z ← simulated e base τ pub shown ny pk i
  save e (pub.choose pk) pk i z

noncomputable def observe : ProbComp (PSObservation GT) :=
  (fun z : PReport GT => (z.1.key,z.2)) <$> signPs p M draw e base τ

theorem observer (ε : ℝ≥0∞)
    (bound : ∀ k u i, Session.tv (realPs p i M e base k u τ)
      (simulated e base τ (published p) (M 0) (visibleNym p M) (PS.publicKey p.bp₂ k) i) ≤ ε) :
    Session.tv (observe p M draw e base τ)
      (simulate draw e base τ (published p) (M 0) (visibleNym p M)) ≤ ε := by
  let sim := fun pk => do
    let i ← draw
    let z ← simulated e base τ (published p) (M 0) (visibleNym p M) pk i
    save e (right p pk) pk i z
  let : MeasurableSpace (PSObservation GT) := ⊤
  have move (k : PS.Secret BLSScalar 6) :
      ((right p (PS.publicKey p.bp₂ k)).toConfig.signer e base).draw k >>= (fun _ =>
        sim (PS.publicKey p.bp₂ k)) =ᵈ sim (PS.publicKey p.bp₂ k) :=
    EvalDistEq.bind_const _ _
  have law := EvalDistEq.bind_right ($ᵗ PS.Secret BLSScalar 6) move
  change Session.tv _ ((DatePm.Ordered.ps p).toConfig.publicKeys >>= sim) ≤ _
  rw [PSDate.Config.publicKeys,bind_map_left,Session.tv]
  refine le_trans (le_of_eq (measureETVDist_congr EvalDistEq.rfl law.symm)) ?_
  simp only [observe,signPs,map_bind,Functor.map_map]
  refine DateComparison.mix_cost _ _ _ _ fun k => ?_
  refine DateComparison.mix_cost _ _ _ _ fun u => ?_
  unfold sim
  refine DateComparison.mix_cost _ _ _ _ fun i => ?_
  let pk := PS.publicKey p.bp₂ k
  let C := right p pk
  have h := (Session.postprocess _ _ (save e C pk i)).trans (bound k u i)
  simp only [TripleReplay.recorded,TripleReplay.ps,map_bind,map_pure,bind_map_left]
  exact h

end DeviceBinding.TripleProfile.Swap
