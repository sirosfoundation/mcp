-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.DatePreparation
import DeviceBinding.DateReplay

/-! # Recomputing the DATE digest on the BBS commitment vector

Only an old BBS reply can alter the rejection probability. An arbitrary
DATE cache, including the exact next DATE address, is allowed for free
in this completeness statement. Both pre-read and post-read rejections
retain the actual final cache. Privacy uses its own prior-cell charge.
The wallet runs one attempt, with no retry or resampling on failure. -/

namespace DeviceBinding.DateComparison
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
open BbsDate.Config.Single (Table Coins Points Recipe)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {N L U : ℕ} {Msg : Type} {C : BbsDate.Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
local notation "Trial" => BbsDate.Config.Single.Result L N Msg

def wasReleased (z : Trial) := z.1.isSome

/-- Only the rejection bit is projected here. The underlying run still
performs its DATE lookup, even on a failed response. -/
theorem core_clear (σ : Table) (clear : ∀ a, σ (p.scalarKey a) = none) :
    wasReleased <$> p.run w σ =ᵈ wasReleased <$> p.run w (fun _ => none) := by
  classical
  simp only [BbsDate.Config.Single.run,map_bind]
  refine EvalDistEq.rfl.bind fun u => EvalDistEq.rfl.bind fun t => ?_
  unfold BbsDate.Config.Single.play
  split
  next nz =>
    let r : Nonzero BLSScalar × Nonzero BLSScalar :=
      (⟨u.1.1,nz.1⟩,⟨u.1.2,nz.2⟩)
    let a := first p.stmt w r u.2
    dsimp only
    rw [roStep_run_fresh _ _ (clear a),roStep_run_fresh (p.scalarKey a) (fun _ => none) rfl]
    simp only [bind_map_left,map_bind,map_pure]
    refine EvalDistEq.rfl.bind fun b => ?_
    simp only [wasReleased,apply_ite Option.isSome,Option.isSome_some,Option.isSome_none]
    exact (EvalDistEq.bind_const _ _).trans (EvalDistEq.bind_const _ _).symm
  next => rfl

variable (d : Recipe N) (σ : Table)

def CoreCover (prior : Finset BbsDate.Addresses) : Prop :=
  ∀ v a, (σ ((p.install v).scalarKey a)).isSome → (p.install v).scalarKey a ∈ prior

theorem abort_rebuilt {x : BLSScalar} (ok : p.Eligible w x)
    (prior : Finset BbsDate.Addresses) (cover : CoreCover p σ prior) :
    Pr{let z ← p.rebuilt w d σ}[z.1 = none] ≤
      (prior.card : ℝ≥0∞) / blsOrder + BbsDate.Config.Single.allowance U N := by
  classical
  let hit := fun r : Coins N => ∃ a ∈ prior, p.Names a (p.actual w r C.date.position)
  have small : Pr{let r ← $ᵗ (Coins N)}[hit r] ≤ (prior.card : ℝ≥0∞) / blsOrder := by
    rw [div_eq_mul_inv]
    exact prEvent_exists_finset_le_card_mul _ _ _
      (fun a _ => p.cell_le w a)
  let bad := fun r => hit r ∨ ¬ ∀ i, p.actual w r i ≠ 0
  have bad_le := (prEvent_or_le ($ᵗ (Coins N)) hit
    (fun r => ¬ ∀ i, p.actual w r i ≠ 0)).trans (add_le_add small (p.identities_le w))
  unfold BbsDate.Config.Single.rebuilt
  rw [BbsDate.Config.Single.allowance,← add_assoc]
  refine (prEvent_bind_le_prEvent_add_of_support _ _ bad _
    (ε := bbsFirstAttemptLoss U N) ?_).trans (add_le_add bad_le le_rfl)
  intro r _ good
  let v := p.actual w r
  let u := p.route d v
  have nz : ∀ i, u.actual w r i ≠ 0 := not_not.mp (not_or.mp good).2
  have free : ∀ a, σ ((u.install v).scalarKey a) = none := by
    intro a
    by_contra busy
    exact (not_or.mp good).1 ⟨_,cover v a (Option.isSome_iff_ne_none.mpr busy),
      (p.install v).scalarNames a⟩
  let w' := BbsDate.Config.Single.opened w r
  have E := (core_clear (u.install v) w' σ free).prEvent_eq (fun b => b = false)
  simp only [prEvent_map,wasReleased,Option.isSome_eq_false_iff,Option.isNone_iff_eq_none] at E
  change Pr{let z ← u.launch w σ r}[z.1 = none] ≤ _
  rw [BbsDate.Config.Single.launch,ite_eq_left nz]
  change Pr{let z ← (u.install v).run w' σ}[z.1 = none] ≤ _
  rw [E]
  exact (u.install v).reject w' x
    (u.reblind w x ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩ r) nz

def MatchesBbs (o : BbsDate.Packet L N Msg) : Prop :=
  o.statement.nonce = p.nonce ∧
  o.digest = d C.issuer.point C.context (C.dateView o).nonce o.statement.fields.commitments

theorem rebuilt_fields {z : Trial} (hz : z ∈ support (p.rebuilt w d σ))
    {o : BbsDate.Decorated (BbsDate.Packet L N Msg)} (some : z.1 = .some o) :
    MatchesBbs p d o.1 := by
  classical
  rw [BbsDate.Config.Single.rebuilt,mem_support_bind_iff] at hz
  obtain ⟨r,_,hz⟩ := hz
  unfold BbsDate.Config.Single.launch at hz
  split at hz
  · simp only [BbsDate.Config.Single.run,mem_support_bind_iff] at hz
    obtain ⟨u,_,t,_,hz⟩ := hz
    unfold BbsDate.Config.Single.play at hz
    split at hz
    · simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
      obtain ⟨_,_,_,_,rfl⟩ := hz
      dsimp only at some
      split at some
      · cases some
        exact ⟨rfl,rfl⟩
      · contradiction
    · rw [support_pure,Set.mem_singleton_iff] at hz
      subst z
      contradiction
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    contradiction

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
local notation "B" => BbsDate.setting (C.ports e) C.check

theorem bbs_rebuilt_stable (reg : ∀ v, (p.install v).Registered)
    {x : BLSScalar} (ok : p.Eligible w x)
    {z : Trial} (hz : z ∈ support (p.rebuilt w d σ)) :
    Stable B σ z := by
  rw [BbsDate.Config.Single.rebuilt,mem_support_bind_iff] at hz
  obtain ⟨r,hr,hz⟩ := hz
  let u := p.route d (p.actual w r)
  have reg' (v : Points N) : (u.install v).Registered :=
    ⟨(reg v).layout,(reg v).bp,(reg v).pk,(reg v).raw,(reg v).nodup,(reg v).hidden⟩
  refine bbs_replay e u w reg' (x := x) ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩ σ ?_
  rw [BbsDate.Config.Single.wallet,mem_support_bind_iff]
  exact ⟨r,hr,hz⟩

theorem bbs_rebuilt_decision (reg : ∀ v, (p.install v).Registered)
    {x : BLSScalar} (ok : p.Eligible w x)
    (prior : Finset BbsDate.Addresses) (cover : CoreCover p σ prior) :
    Pr{let z ← recorded B (p.rebuilt w d σ)}[z.2.1 ≠ some true] ≤
      (prior.card : ℝ≥0∞) / blsOrder + BbsDate.Config.Single.allowance U N :=
  (failure_eq B σ _ (fun _ h => bbs_rebuilt_stable p w d σ e reg ok h)).trans_le
    (abort_rebuilt p w d σ ok prior cover)

end DeviceBinding.DateComparison
