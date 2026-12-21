-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import Verify.Six
import DeviceBinding.SharpPmReport

/-! Two genuine displays on one holder key with the second display using the first
display's final table. Each packet passes eager verification there with no writes.
The witness asserts support, with no conditioning in the quantitative game. -/
namespace DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
open DeviceBinding.AcceptedTranscript DeviceBinding.AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.SharpVec OracleComp OracleSpec ENNReal
open Honest Honest.Online Show DeviceBinding.DatePm MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

variable {L N D k : ℕ} (p : Config L N D) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (x : BLSScalar) {Raw : Type} (pol : Policy L Raw)
    [DecidableEq (Address L N D)]

def CanCheck (m : Item L Raw) (r : Signature) (i : PluginNonce)
    (t c : Exposure.Tbl L N D) : Prop :=
  ∃ o : Out L N D k, ((some o,c),some true,c) ∈ support (live p hash pm cyclic x pol m (some r) i t) ∧
    (check p hash pm x (i,o.1)).run c = pure (true,c)

theorem supported_check (setup : Setup p x) (m : Item L Raw) (r : Signature)
    (h : allowed p pm pol m) (hr : some r ∈ support (sign p x pol m))
    (i : PluginNonce) (t : Exposure.Tbl L N D) :
    ∃ c, CanCheck p hash pm cyclic x pol m r i t c := by
  rw [sign,support_map] at hr
  obtain ⟨d,_,hd⟩ := hr
  have E := (exactRow p x pol m d).symm
  change reply p x pol (m.2,d) = some r at hd
  rw [hd] at E
  obtain ⟨_,ready⟩ := ready_of_issue p x pol m.2.2 m.2.1 m.1 setup h.1 d (a:=pack p pol m r) E
  let w := Honest.credential m.1 (pack p pol m r).input r
  have act := h.2
  have ok : Show.Valid p pm w x := ⟨ready,act.allowed,act.count,act.op,act.bp,act.nz,act.diff⟩
  let σ : Honest.Table L N D := fun j => t (.inr j)
  let τ : Last.Table := fun j => t (.inl j)
  have rate : 0 < Pr{let z ← Show.display p i hash pm cyclic w σ τ}[release (nym p pm w) z ≠ none] := by
    rw [release_exact p i hash pm cyclic w σ τ x ok]
    apply pos_iff_ne_zero.mpr
    apply pow_ne_zero
    apply ne_of_gt
    rw [tsub_pos_iff_lt,SharpDate.Honest.fee,ENNReal.inv_lt_one]
    exact_mod_cast (by decide : 1 < blsOrder)
  obtain ⟨z,hz,hrel⟩ := (prEvent_pos_iff _ _).mp rate
  obtain ⟨o,sent,valid,cells⟩ := (display_support p i hash pm cyclic w σ τ x ok hz).2.2.2.mp hrel
  have good := (answer_iff p hash pm x (i,o.1) o.2).mpr valid
  refine ⟨Show.cache z,o,?_,?_⟩
  · rw [live,Exposure.actual,support_map]
    refine ⟨Show.report p i hash pm x (nym p pm w) z,?_,?_⟩
    · rw [Show.observed,support_map]
      exact ⟨z,hz,rfl⟩
    · have eq : Show.checked p i hash pm x o = true := good
      simp only [Exposure.project,Show.report,sent,Option.map_some,eq]
  · rw [check_run,fetch,WordReader.collect_run_cached _ (Show.cache z) o.2 cells,map_pure]
    dsimp only
    rw [good]

end DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager

namespace DeviceBinding.DateComparison.Six.Sharp.Group.Eager
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket SharpVec SharpVec.Honest SharpVec.Honest.Online SharpVec.WithPm
open Socket.Credential OracleComp OracleSpec ENNReal SharpVec.WithPm.Mixed
open Socket.Credential.MultiUser
set_option exponentiation.threshold 1024
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
variable (p : Parameters) (u : BLSScalarˣ)
local notation "C" => install p u
local notation "F" => DatePm.Example.pmPort p

open DeviceBinding.SharpVec.WithPm.Mixed.Group.Eager
local notation "H" => withFamily p
variable [DecidableEq (SharpVec.Address 6 2 1)]

theorem sampled_feasible :
    0 < Pr{let z ← DeviceBinding.SharpVec.Honest.Online.keys}[z = u] ∧
    Setup C u ∧ AdmitsSeeds C F policy ∧
    ∃ (m w : Record) (v : BLSScalarˣ) (r s : Signature), m 1 ≠ w 1 ∧
      let fresh : Mixed.Group.Memory 2 1 Events := Mixed.Group.initial [] 2
      let pk := v.val • (C).bases.holderBase
      let b := Mixed.Group.insertKey fresh.accounts 0 v
      0 < Pr{let z ← Mixed.Group.prepare C F policy own fresh (.register 0)}[z = (.skip,⟨[],b,.publish pk⟩)] ∧
      allowed C F policy (item p v m) ∧ allowed C F policy (item p v w) ∧
      0 < Pr{let y ← Mixed.sign C u policy (item p v m)}[y = some r] ∧
      0 < Pr{let y ← Mixed.sign C u policy (item p v w)}[y = some s] ∧
      ∀ (i j : PluginNonce) t, ∃ t₁ t₂,
        CanCheck C H F p.cyclic u policy (item p v m) r i t t₁ ∧
        CanCheck C H F p.cyclic u policy (item p v w) s j t₁ t₂ := by
  obtain ⟨key,_,_,setup,seeds',m,w,v,r,s,ne,draw,a,b,R,S'⟩ := Group.sampled_feasible p u
  refine ⟨key,setup,seeds',m,w,v,r,s,ne,draw,a,b,R,S',?_⟩
  obtain ⟨_,hr,rfl⟩ := (prEvent_pos_iff _ _).mp R
  obtain ⟨_,hs,rfl⟩ := (prEvent_pos_iff _ _).mp S'
  intro i j t
  obtain ⟨t₁,one⟩ := supported_check C H F p.cyclic u policy setup (item p v m) r a hr i t
  obtain ⟨t₂,two⟩ := supported_check C H F p.cyclic u policy setup (item p v w) s b hs j t₁
  exact ⟨t₁,t₂,one,two⟩

end DeviceBinding.DateComparison.Six.Sharp.Group.Eager
