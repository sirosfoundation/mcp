-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TripleDeviceLive

/-! # Check the typed issuer-specific presentation from public data

Expose the issuer key, nonce, optional packet and final cache, including
the cache returned on an abort. Erase the issuer state, log, preparation,
device draws and prover's four answers. Recompute the verifier's four
addresses against the setting registered for the exposed key. -/

namespace DeviceBinding.PSFour.Typed.ByIssuer

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot
open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
open Six (Provision request registered)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (pk : Issuer) (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => Answer 4
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => setup pk p

abbrev Public (p : Provision) (GT : Type) :=
  Σ key : Issuer, PluginNonce × Option (setup key p).Packet × Cache (PSFour.Address GT 6 6 0) (Answer 4)

def expose (z : Trace p d GT) : Public p GT :=
  ⟨z.1.2.1.key,z.2.1,z.2.2.2.2.1.map Prod.fst,z.2.2.2.2.2⟩

noncomputable def reads (o : (S).Packet) (c : Cache H A) : Fin 4 → A :=
  fun i => (c ((S).keys e o i)).getD default

def Verifies (v : Public p GT) : Prop :=
  let setting := setup v.1 p
  let c := v.2.2.2
  ∃ o, v.2.2.1 = some o ∧
    let a := reads v.1 p e o c
    (∀ i, c (setting.keys e o i) = some (a i)) ∧ setting.Coherent o ∧
    o.scalar.issuer = v.1 ∧ o.scalar.nonce.val = v.2.1.val ∧
    (setting.C.setting e).accepts (o.scalar,fun i => (a i.castSucc).1)
      (fun i => (a i.castSucc).1) = true ∧ setting.deviceAccepts o (a 3)

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem public_check (z : Trace p d GT) (hz : success p d e z) :
    Verifies p e (expose p d z) := by
  obtain ⟨⟨_,_,_,_,key,o,a,send,⟨coh,hk,hn,firstThree,dev⟩,cells,_⟩,_⟩ := hz
  have eq : reads z.1.2.1.key p e o z.2.2.2.2.2 = a := by
    funext j
    simp only [reads,cells,Option.getD_some]
  refine ⟨o,?_,?_⟩
  · simp only [expose,send,Option.map_some]
  · simp only [expose,eq]
    exact ⟨cells,coh,hk.trans key.symm,hn,firstThree,dev⟩

variable (nonce : ProbComp PluginNonce) (direct : Bool)
local notation "released" => expose p d <$> live p d e base nonce direct

theorem public_complete (small : FourWalletRetry.SmallSaltFibres p.digest) :
    Pr{let v ← released}[¬ Verifies p e v] ≤ Six.maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ := by
  rw [prEvent_map]
  exact (prEvent_mono _ _ _ (fun z h t => h (public_check p d e z t))).trans
    (complete p d e base nonce direct small)

/-- No conditioning on issuance, completion or a particular issuer key. -/
theorem public_nonce :
    (fun z => z.2.1) <$> released =ᵈ nonce := by
  simp only [live,expose,Functor.map_map,map_bind]
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (Six.issue p e base (rawMessages d)) nonce)
  refine EvalDistEq.bind_right _ fun x => ?_
  have h : (nonce >>= fun i => pure i) =ᵈ nonce := by simp
  refine EvalDistEq.trans ?_ h
  refine EvalDistEq.bind_right _ fun i => ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const (Six.tapes p direct) (pure i))
  refine EvalDistEq.bind_right _ fun a => ?_
  rw [map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const _ _

end DeviceBinding.PSFour.Typed.ByIssuer
