-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TripleIssuance
import DeviceBinding.DatePmSharedOverlap

/-! # The two actual privacy applications at rebuilt issuer contexts

Keep each entire returned packet and table or abort and table. The
disclosure and displayed pseudonym are allowed public inputs. BBS uses
an issuer sample, PS a public generator. The two comparisons are within
each application. The statement does not compare the credential proofs
of the different issuers to one another. -/

namespace DeviceBinding.TripleProfile
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal AnonymousEnrollment
open DateComparison.Six (Record Points VectorKey)
open DatePm.Ordered (stripped witness sameVisible)
open BbsDatePm.Config (State empty)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (n : Nonce) (M : Record) (a : BlsG1) (c : BLSScalar)

local notation "B" => left p n
local notation "S" => template p n M
local notation "W" => witness p n M a c
local notation "R" => recipe p (M 0) (visibleNym p M)

theorem installed_public (v : Points) :
    ((S).route R v).install v = ((template p n (stripped (M 0))).route R v).install v := by
  have eq := sameVisible p M
  unfold template DatePm.Ordered.single BbsDate.Config.Single.route
    BbsDate.Config.Single.install HolderInputs.statement
  simp only [eq]
  congr 2

noncomputable def publicBbs (shown : BLSScalar) (ny : BlsG1) (aux : IssuerSample BlsG1) (τ : State) :=
  (B).publicRun (template p n (stripped shown)) (recipe p shown ny)
    (by decide) false aux ny τ

noncomputable def realBbs (τ : State) := (B).rebuilt S W R (by decide) false τ

theorem privateBbs (ok : Ready p n M a c) (aux : IssuerSample BlsG1) (ha : aux.Valid p.x)
    (τ : State) (prior : Finset BbsDatePm.Addresses) (cover : (B).covered S R τ prior) :
    Session.tv (realBbs p n M a c τ) (publicBbs p n (M 0) (visibleNym p M) aux τ) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  have bound := (B).publicPrivacy S W R (by decide) false p.x ok.credential ok.seed aux ha τ prior cover
  have ny : (B).nym S W = visibleNym p M := (computed p n (0,0) M a c).1.trans (polynomial p (0,0) M)
  rw [ny] at bound
  refine Eq.trans_le (congrArg (Session.tv (realBbs p n M a c τ)) ?_) bound
  unfold publicBbs BbsDatePm.Config.publicRun
  congr 1
  funext v
  unfold BbsDatePm.Config.guarded BbsDatePm.Config.simPrepared BbsDate.Config.Single.launchSim
  rw [installed_public p n M v]
  rfl

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (sk : PS.Secret BLSScalar 6) (u : BLSScalarˣ)
    [DecidableEq (PSDatePm.Address GT 6 2 1)]
local notation "K" => PS.publicKey p.bp₂ sk
local notation "P" => right p K
local notation "Y" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig P) base M sk u

noncomputable def pluginNonce : PluginNonce :=
  (template p n (stripped 0)).ds.nonce

noncomputable def publicPs (pk : VectorKey) (shown : BLSScalar) (ny : BlsG1) (τ : PTable GT) :=
  let C := right p pk
  let nonce := pluginNonce p n
  C.boundAfter e (digest p shown ny C.context nonce) p.cyclic base.val τ
    ⟨pk,fun _ => shown,nonce,ny⟩

noncomputable def realPs (τ : PTable GT) :=
  (P).boundRead e Y (S).ds.nonce (digest p (M 0) (visibleNym p M) (P).context (S).ds.nonce)
    p.cyclic τ

theorem privatePs (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (ok : (DatePm.Ordered.ps p).Ready M)
    (τ : PTable GT) (prior : Finset (PSDatePm.Address GT 6 2 1))
    (cover : ∀ d, (P).Covers τ (S).ds.nonce d prior) :
    Session.tv (realPs p n M e base sk u τ)
      (publicPs p n e base K (M 0) (visibleNym p M) τ) ≤
        (prior.card : ℝ≥0∞) / blsOrder := by
  obtain ⟨_,_,valid,ny⟩ := fresh p M e base sk u ok
  have E := (P).bound_prior e Y (S).ds.nonce
    (digest p (M 0) (visibleNym p M) (P).context (S).ds.nonce)
    p.cyclic base.val τ gen valid cover
  unfold PSDatePm.Config.publish at E
  rw [ny] at E
  exact E

/-- Both samplers take only public values. The same displayed pseudonym
and disclosure are sufficient even for two different valid dates. -/
noncomputable def Shown (pk : VectorKey) (aux : IssuerSample BlsG1) (τ : State) (σ : PTable GT)
    (m : Record) :=
  (publicBbs p n (m 0) (visibleNym p m) aux τ,
    publicPs p n e base pk (m 0) (visibleNym p m) σ)

omit [DecidableEq (PSDatePm.Address GT 6 2 1)] in
theorem twoInputs :
    ∃ M V : Record, M 0 = V 0 ∧ M 1 ≠ V 1 ∧ visibleNym p M = visibleNym p V ∧
      (∃ a c, Ready p n M a c) ∧ (∃ a c, Ready p n V a c) := by
  obtain ⟨M,V,vis,diff,ready,rv,num,nv,ny⟩ := DatePm.Ordered.twoFeasible p
  obtain ⟨b,ne,den⟩ := DatePm.Example.exponent p
  have signed (m : Record) (ok : (DatePm.Ordered.ps p).Ready m)
      (nz : Bm p.gen p.domain m ≠ 0) : ∃ a c, Ready p n m a c := by
    obtain ⟨sg,eq⟩ := checkedBbsSign_success p.gen p.domain p.x b m p.x_ne ne den nz
    obtain ⟨cr,seed⟩ := install p n m _ b ok ne nz eq
    exact ⟨_,b,ok,ok.admits,sg,cr,seed⟩
  have eq : visibleNym p M = visibleNym p V :=
    (polynomial p (0,0) M).symm.trans (ny.trans (polynomial p (0,0) V))
  exact ⟨M,V,vis,diff,eq,signed M ready num,signed V rv nv⟩

theorem samePublic (pk : VectorKey) (aux : IssuerSample BlsG1) (τ : State) (σ : PTable GT)
    (V : Record) (vis : M 0 = V 0) (ny : visibleNym p M = visibleNym p V) :
    Shown p n e base pk aux τ σ M = Shown p n e base pk aux τ σ V := by
  unfold Shown
  rw [ny,vis]

end DeviceBinding.TripleProfile
