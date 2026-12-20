-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DateObserved
import DeviceBinding.DateSelectedSix

/-! # PS public observation with a sampled issuer and prior cache

The real projection removes the private holder and retains the actual
issuer key. In the simulator a public key is sampled with the same law.
Both perform verification on the cache returned by their respective
wallets. The signing draw precedes the nonce in the real experiment.
-/

namespace DeviceBinding.DateComparison.Six

open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3600000
set_option maxRecDepth 8192

structure PSetup where
  config : PSDate.Config 6 2 1 BLSScalar
  cyclic : Function.Bijective (fun r : BLSScalar => r • config.pg.Y1)
  digest : ByteArray → BindingDigest

def pPublic (p : Parameters) : PSetup := ⟨config p,p.cyclic,p.digest⟩

def pluginNonce (i : Nonce) : PluginNonce :=
  ⟨octets i.val,by
    have length : (octets i.val).length = 32 := Array.length_toList.trans i.property
    omega⟩

abbrev PVisible (GT : Type) := VectorKey × Nonce ×
  Report (PSDate.Address GT 6 2 1) (PSDate.Packet 6 2 1 BLSScalar)

variable (p : Parameters) (M : Record) (draw : ProbComp Nonce)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    [DecidableEq (PSDate.Address GT 6 2 1)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (τ : PTable GT)

noncomputable def pView : ProbComp (PVisible GT) :=
  (fun z : PReport GT => (z.1.key,z.2)) <$> signPs p M draw e base τ

noncomputable def pContinuation (pub : PSetup) (shown : BLSScalar) (pk : VectorKey) :
    ProbComp (PVisible GT) := do
  let C := ByIssuer.install pub.config contextPs pk
  let i ← draw
  let wallet := C.rebuildSim e pub.cyclic (pluginNonce i) (recipePs pub.digest)
    base.val τ pk (fun _ => shown)
  (fun z => (pk,i,z)) <$> recorded (C.setting e) (packetOf <$> wallet)

noncomputable def pSim (pub : PSetup) (shown : BLSScalar) :=
  pub.config.publicKeys >>= pContinuation draw e base τ pub shown

def PCover (prior : Finset (PSDate.Address GT 6 2 1)) : Prop :=
  ∀ pk i j v, (pp p pk).named (pluginNonce i) j v → (τ j).isSome → j ∈ prior

theorem pPrivate (ready : (DatePm.Ordered.ps p).Ready M)
    (gen : Function.Surjective fun r : BLSScalar => r • base.val)
    (prior : Finset (PSDate.Address GT 6 2 1)) (cover : PCover p τ prior) :
    Session.tv (pView p M draw e base τ) (pSim draw e base τ (pPublic p) (M 0)) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  let sim := pContinuation draw e base τ (pPublic p) (M 0)
  let : MeasurableSpace (PVisible GT) := ⊤
  have move (k : PS.Secret BLSScalar 6) :
      ((pp p (PS.publicKey p.bp₂ k)).signer e base).draw k >>= (fun _ =>
        sim (PS.publicKey p.bp₂ k)) =ᵈ sim (PS.publicKey p.bp₂ k) :=
    EvalDistEq.bind_const _ _
  have law := EvalDistEq.bind_right ($ᵗ PS.Secret BLSScalar 6) move
  unfold pSim PSDate.Config.publicKeys
  rw [bind_map_left,Session.tv]
  refine le_trans (le_of_eq (measureETVDist_congr EvalDistEq.rfl law.symm)) ?_
  simp only [pView,signPs,map_bind,map_pure]
  refine mix_cost _ _ _ _ fun k => ?_
  refine mix_cost _ _ _ _ fun u => ?_
  unfold sim pContinuation
  refine mix_cost _ _ _ _ fun i => ?_
  let pk := PS.publicKey p.bp₂ k
  let C := pp p pk
  let w := C.issuedHolder base M k u
  have ok := C.issuedValid e base M ready.lo ready.hi k u
  have h := C.rebuilt_privacy e p.cyclic w (pluginNonce i) (recipePs p.digest)
    base.val τ gen ok prior (cover pk i)
  let real := C.rebuilt e p.cyclic w (pluginNonce i) (recipePs p.digest) τ
  let ideal := C.rebuildSim e p.cyclic (pluginNonce i) (recipePs p.digest)
    base.val τ w.key (w.record ∘ C.rev)
  let save := fun (z : Report (PSDate.Address GT 6 2 1) (PSDate.Packet 6 2 1 BLSScalar)) =>
    (pk,i,z)
  change Session.tv (recorded (C.setting e) (packetOf <$> real) >>= pure ∘ save)
    (save <$> recorded (C.setting e) (packetOf <$> ideal)) ≤ _
  rw [← map_eq_bind_pure_comp]
  exact (keep_cost _ _ save).trans
    ((replay_cost (C.setting e) _ _).trans ((keep_cost real ideal packetOf).trans h))

theorem pFresh (ready : (DatePm.Ordered.ps p).Ready M)
    (gen : Function.Surjective fun r : BLSScalar => r • base.val) :
    pView p M draw e base (fun _ => none) =ᵈ
      pSim draw e base (fun _ => none) (pPublic p) (M 0) := by
  have eq := pPrivate p M draw e base (fun _ => none) ready gen ∅
    (fun _ _ _ _ _ h => nomatch h)
  rw [Finset.card_empty,Nat.cast_zero,ENNReal.zero_div] at eq
  exact Session.eq_of_zero eq

end DeviceBinding.DateComparison.Six
