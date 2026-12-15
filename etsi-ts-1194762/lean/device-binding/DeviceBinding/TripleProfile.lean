-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.TripleReplay
import DeviceBinding.DateProfile
import DeviceBinding.DatePmHonestPorts
import DeviceBinding.DatePmPairedOverlap

/-! # Two real plugins on a replacement credential

This typed test deliberately overlaps the DATE position and the linear
coefficient of the pseudonym. The sorted commitment list is [1,2].
The scope and the coefficient order [2,1] are fixed before presentation.
Both issuers sign the same six values with disclosure at zero. The public
digest includes the new issuer context, nonce, disclosure, pseudonym and
fresh commitments. It is an application-specific test, not an Annex wire
claim. In particular it uses no assumption of independence or injectivity
of the digest. -/

namespace DeviceBinding.TripleProfile
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential BbsVectorPrivacy AnonymousEnrollment
open OracleComp OracleSpec ENNReal DatePm.Ordered
open DateComparison.Six (Record Points VectorKey contextBbs contextPs)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable (p : Parameters) (n : Nonce) (k : VectorKey)

def scope : Octets :=
  octets "+PM/1".toUTF8 ++ [1,2,1,2,1] ++ (ps p).pm.context.params.val

noncomputable def left : BbsDatePm.Config 6 2 2 BLSScalar :=
  {bbs p n with context := contextBbs (bbs p n).issuer.point ++ scope p}

def right : PSDatePm.Config 6 2 1 2 BLSScalar :=
  {ps p with context := contextPs k ++ scope p}

def digest (shown : BLSScalar) (nym : BlsG1) (ctx : Octets) (nonce : PluginNonce)
    (points : Points) :=
  p.digest (bytes (framePresentationHeader nonce.val ctx ++ frameUint 32 shown.val ++
    frameBlsCorePointWords (fun _ : Fin 1 => nym) ++ frameBlsCorePointWords points))

def recipe (shown : BLSScalar) (nym : BlsG1) : BbsDate.Config.Single.Recipe 2 :=
  fun _ => digest p shown nym

local notation "B" => left p n
local notation "P" => right p k
theorem installed :
    DatePm.SameConfig B P ∧
    (B).setup.domainAt (B).issuer.point = some p.domain ∧
    (B).context = contextBbs (B).issuer.point ++ scope p ∧
    (P).context = contextPs k ++ scope p ∧ (B).context ≠ (P).context ∧
    (P).pm.hashToCurve pseudonymScopeDST (P).pm.context.params.val = some p.op ∧
    (P).pm.hashToScalar pseudonymScalarDST (P).pm.context.params.val = some p.z ∧
    (B).indexes (B).date.position = 1 ∧ (P).pos (P).date.position = 1 ∧
    (B).indexes ∘ (B).pm.positions = ![2,1] ∧ (P).pos ∘ (P).pm.positions = ![2,1] ∧
    (P).date.position = (P).pm.positions 1 ∧ (P).pm.positions 0 ≠ (P).date.position := by
  refine ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,p.domainRead,rfl,rfl,?_,p.scopeRead,p.zRead,
    DatePm.Ordered.layout p n⟩
  exact fun eq => (by decide : (0x42 : UInt8) ≠ 0x50) (List.cons.inj eq).1

variable (M : Record) (a : BlsG1) (c : BLSScalar)
local notation "W" => witness p n M a c

noncomputable def template : (B).toConfig.Single 5 :=
  let u := single p n M 0
  ⟨u.nonce,u.digest,u.disclosed,u.visible,u.stmt,u.cyclic⟩

local notation "S" => template p n M

noncomputable def layout (v : Points) : ((S).install v).Registered := by
  let old := registered p n M 0 v
  refine ⟨fun z => ?_,old.bp,old.pk,old.raw,old.nodup,old.hidden⟩
  let h := old.layout z
  exact ⟨h.hidden,h.enumeration,h.positions,h.committed,h.generators,h.visible,h.pedersen,
    h.commitments,h.ordered,h.bound,h.count,h.countBound⟩

theorem polynomial :
    (P).polynomial M = (M 2 + M 1 * p.z) • p.op := by
  change Pseudonym.polynomialValue p.z (fun i => M ((P).pos ((P).pm.positions i))) • p.op = _
  rw [Pseudonym.polynomialValue,Fin.sum_univ_two]
  change ((M 2 * p.z ^ (0 : ℕ)) + M 1 * p.z ^ (1 : ℕ)) • p.op = _
  simp

theorem computed :
    (B).nym S W = (P).polynomial M ∧ (P).polynomial M = (M 2 + M 1 * p.z) • p.op := by
  exact ⟨same_nym p n M 0 a c,polynomial p k M⟩

structure Ready : Prop where
  vector : (ps p).Ready M
  accepted : (B).admits M
  issued : checkedBbsSign p.gen p.domain p.x c M = some (a,c)
  credential : (S).Eligible W p.x
  seed : (B).ValidSeed S W

theorem install (h : (ps p).Ready M) (ne : c ≠ 0) (num : Bm p.gen p.domain M ≠ 0)
    (sig : SigEq p.gen p.domain p.x M a c) :
    (S).Eligible W p.x ∧ (B).ValidSeed S W := by
  have E := eligible p n M 0 a c h ne num sig
  have F := valid p n M 0 a c h
  exact ⟨⟨E.issued,E.pedersen,E.lo,E.hi⟩,
    ⟨F.count,F.op,F.bp,F.nz,F.diff,F.nonzero⟩⟩

theorem feasible :
    ∃ (M : Record) (a : BlsG1) (c : BLSScalar),
      M 1 = 1 ∧ M 2 ≠ M 1 ∧ Ready p n M a c := by
  obtain ⟨m,A,t,diff,one,ok,adm,nz,_,num,signed,eq⟩ := DatePm.Ordered.feasible p n
  obtain ⟨cr,seed⟩ := install p n m A t ok nz num eq
  exact ⟨m,A,t,one,diff,ok,adm,signed,cr,seed⟩

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) (sk : PS.Secret BLSScalar 6) (u : BLSScalarˣ)

local notation "K" => PS.publicKey p.bp₂ sk
local notation "R" => right p K
local notation "Y" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig R) base M sk u

theorem fresh (ok : (ps p).Ready M) :
    (Y).key = K ∧ (R).context = contextPs (Y).key ++ scope p ∧
    (R).Valid e Y ∧ (R).nym Y = (M 2 + M 1 * p.z) • p.op := by
  let cr := (R).toConfig.issuedValid e base M ok.lo ok.hi sk u
  exact ⟨rfl,rfl,⟨cr,ok.admits,ok.count,ok.op,ok.bp,ok.nz,ok.diff⟩,
    polynomial p K M⟩

end DeviceBinding.TripleProfile
