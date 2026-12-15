-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TripleDevicePublic

/-! # The registered BBS wallet and the issuer-indexed PS device wallet

One record, one device and a single fresh 32-byte nonce. The BBS
credential is fixed before sampling. The PS issuer is sampled and
queried before that nonce. The two wallets recompute their own context,
raw message and digest and use separate caches. The BBS check consumes
the registered bytes. The PS check consumes a typed public packet.
The joint trace is an analysis object, not the input to either verifier. -/

namespace DeviceBinding.PSFour.Typed.ByIssuer

open Star Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot AnonymousEnrollment G9 G2 G1
open SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (d : {s : P256Scalar // s ≠ 0})
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
    (b : Parameters) (ex : (Fin 6 → BLSScalar) → BLSScalar) (direct : Bool)
    [DecidableEq GT]
local notation "coins" => (Six.issuedNonce <$> ($ᵗ Fin (2^256) : ProbComp _))
local notation "ps" => Six.fromBbs b
local notation "runPS" => live ps d e base coins direct
local notation "bs" => Six.registeredCheck d e b ex
local notation "avg" => (($ᵗ Fin (2^256) : ProbComp _) >>= fun j => bs (Six.registeredNonce j))

noncomputable def joint : ProbComp (Trace ps d GT × Bool) := do
  let z ← runPS
  Prod.mk z <$> bs (Six.asRegistered z.2.1)

local notation "both" => joint d e base b ex direct

theorem ps_marginal : Prod.fst <$> both =ᵈ runPS := by
  unfold joint
  rw [map_bind]
  have h : (runPS >>= fun v => pure v) =ᵈ runPS := by simp
  refine EvalDistEq.trans ?_ h
  refine EvalDistEq.bind_right runPS fun v => ?_
  rw [Functor.map_map,map_eq_bind_pure_comp]
  exact EvalDistEq.bind_const (bs (Six.asRegistered v.2.1)) (pure v)

theorem bbs_marginal : Prod.snd <$> both =ᵈ avg := by
  let g := fun i => bs (Six.asRegistered i)
  have changeN := EvalDistEq.bind_left (public_nonce ps d e base coins direct) g
  rw [Functor.map_map,bind_map_left] at changeN
  conv_rhs at changeN => rw [bind_map_left]
  simp only [Six.asRegistered_issued] at changeN
  refine EvalDistEq.trans ?_ changeN
  unfold joint
  rw [map_bind]
  refine EvalDistEq.bind_right runPS fun v => ?_
  rw [Functor.map_map]
  exact (by simp : id <$> bs (Six.asRegistered v.2.1) =ᵈ bs (Six.asRegistered v.2.1))

omit [DecidableEq GT] in
theorem common_bytes (z : Trace ps d GT) (hz : z ∈ support runPS) :
    (Six.asRegistered z.2.1).val = bytes z.2.1.val := by
  have member : z.2.1 ∈ support coins := by
    rw [← support_eq_of_evalDistEq (public_nonce ps d e base coins direct)]
    simp only [support_map,Set.mem_image]
    exact ⟨expose ps d z,⟨z,hz,rfl⟩,rfl⟩
  rw [support_map] at member
  obtain ⟨j,_,hj⟩ := member
  rw [← hj,Six.asRegistered_issued,Six.issued_bytes]
  rfl

def Pass (z : Trace ps d GT × Bool) : Prop :=
  let m := Six.asRegistered z.1.2.1
  let w := credential d b.gen b.domain b.x (ex (messages d))
  success ps d e z.1 ∧ Verifies ps e (expose ps d z.1) ∧ m.val = bytes z.1.2.1.val ∧
  policy.issue (configuredCoreIssuer _ (b.signingKey m) ex) () (rawMessages d) =
    some (w.signaturePoint,w.signatureExponent) ∧
  (b.publicData policy.readDisclosed m).admitted w b.x ∧ z.2 = true

noncomputable def budget (direct : Bool) : ℝ≥0∞ :=
  Six.maskCost direct + 3 * (2 ^ 128 : ℝ≥0∞)⁻¹ + (2 ^ 123 : ℝ≥0∞)⁻¹

theorem compare (sign : b.Signable d (ex (messages d)))
    (small : FourWalletRetry.SmallSaltFibres b.digest) :
    Pr{let z ← both}[¬ Pass d e b ex z] ≤ budget direct := by
  unfold joint budget
  refine (prEvent_bind_le_prEvent_add_of_support runPS _
    (fun z => ¬ success ps d e z) (fun z => ¬ Pass d e b ex z)
    (ε := (2 ^ 123 : ℝ≥0∞)⁻¹) ?_).trans
      (add_le_add (complete ps d e base coins direct small) le_rfl)
  intro z hz ok
  have pass := not_not.mp ok
  obtain ⟨issued,admitted,_,cost,_⟩ := b.issuedWalletOnFrames
    (Six.asRegistered z.2.1) d ex e sign (fun _ _ _ body _ => small (FourWalletRetry.saltPrefix body))
  rw [prEvent_map]
  refine (prEvent_mono _ _ (fun t => t = false) ?_).trans cost
  intro t miss
  cases t with
  | false => rfl
  | true => exact False.elim (miss ⟨pass,public_check ps d e z pass,
      common_bytes d e base b direct z hz,issued,admitted,rfl⟩)

theorem budget_lt (direct : Bool) : budget direct < 1 := by
  refine lt_of_le_of_lt (add_le_add (Six.loss_tight direct).le le_rfl) ?_
  apply (ENNReal.toReal_lt_toReal (by finiteness) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/-- A consistency witness under the stated group and generator hypotheses.
The signable model used here is not a security claim about a fixed digest. -/
theorem witness
    (bp₁ : BlsG1) (bp₂ : BlsG2) (gen : SigGens BlsG1 6) (ped : PedGens BlsG1)
    (bpRead : readBlsG1 false (bytes pseudonymBasePointOctets) = some bp₁)
    (bp_ne : bp₂ ≠ 0)
    (cyclic : Function.Bijective (fun u : BLSScalar => u • ped.Y1))
    (distinct : ((gen.Q1 :: List.ofFn gen.H).all (fun point => point != 0 && point != gen.P1)) = true ∧
      (gen.Q1 :: List.ofFn gen.H).Nodup) :
    ∃ (q : Parameters) (key : {s : P256Scalar // s ≠ 0}) (a : BLSScalar),
      q.Signable key a ∧ FourWalletRetry.SmallSaltFibres q.digest ∧
      ∀ alt : Bool,
        let run := joint key e base q (fun _ => a) alt
        (Pr{let z ← run}[¬ Pass key e q (fun _ => a) z] ≤ budget alt) ∧
        ∃ v ∈ support run, Pass key e q (fun _ => a) v := by
  obtain ⟨q,key,a,sign,small,_⟩ :=
    jointlySatisfiable e bp₁ bp₂ gen ped bpRead bp_ne cyclic distinct
  refine ⟨q,key,a,sign,small,fun alt => ?_⟩
  have cost := compare key e base q (fun _ => a) alt sign small
  refine ⟨cost,?_⟩
  by_contra no
  have all : Pr{let z ← joint key e base q (fun _ => a) alt}[¬ Pass key e q (fun _ => a) z] = 1 :=
    prEvent_eq_one_of_forall_mem_support _ _ (fun z hz h => no ⟨z,hz,h⟩)
  rw [all] at cost
  exact (budget_lt alt).not_ge cost

end DeviceBinding.PSFour.Typed.ByIssuer
