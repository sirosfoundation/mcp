-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPmGuard
import DeviceBinding.SharpPmDisplay
import DeviceBinding.PmLastSupport
import DeviceBinding.SharpVecExact

/-! Price each preparation exactly once. Independent uniform mask,
identity rejection, arbitrary prior replies and a valid held credential. -/

namespace DeviceBinding.SharpVec.WithPm.Show
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
variable {L N D k : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (pm : PolynomialPseudonymPortConfig N k)

open Honest OracleComp OracleSpec ENNReal
variable (cyclic : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (w : Honest.Credential L) (r : Draw p) (mask : Pseudonym.Openings BLSScalar k)

open DatePm
variable [DecidableEq (Address L N D)] (σ : Honest.Table L N D) (τ : Last.Table)
local notation "G" => p.bases.pg
local notation "F" => (prepared p n hash w r)
local notation "S" => (statement p n hash pm w r)
local notation "M" => (openings p pm w r)
local notation "Y" => Privacy.Observation L N D
local notation "Z" => Record L N D k

local notation "ny" => (nym p pm w)
local notation "E" => (display p n hash pm cyclic w σ τ)
variable (x : BLSScalar)

open SharpDate.Honest (fee)
open SharpDate.Honest.Online.Common (gated_rate)

omit [DecidableEq (Address L N D)] in
theorem last_rate (ok : Valid p pm w x) :
    Pr{let b ← Last.real pm G S τ M}[b.1 ≠ none] = 1 - fee := by
  unfold Last.real
  refine (gated_rate _ _ (fun m => keepMask pm m = true) _ 1 ?_ ?_).trans ?_
  · intro m good
    refine prEvent_eq_one_of_forall_mem_support _ _ fun b hb => ?_
    have y := (Last.support_step pm G S τ M m hb).2.2
    rw [ite_eq_left (show (Pseudonym.representation G (pm.native S) m).2 ≠ 0 from
      of_decide_eq_true good)] at y
    obtain ⟨_,_,proof⟩ := y
    rw [proof]
    exact Option.some_ne_none _
  · intro m bad
    refine prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => ?_
    have y := (Last.support_step pm G S τ M m hb).2.2
    split at y
    · rename_i h
      exact (bad (decide_eq_true h)).elim
    · rw [y]
      exact fun h => h rfl
  · rw [mul_one,mask_exact pm ok.count ok.op]

theorem release_exact (ok : Valid p pm w x) :
    Pr{let z ← E}[release ny z ≠ none] = (1 - fee) ^ (N + 2) := by
  let src : ProbComp (Draw p × Honest.Result L N D) := do
    let t ← draws p
    let y ← readPacket p n hash cyclic w σ t
    pure (t,y)
  let after := fun a : Draw p × Honest.Result L N D =>
    next τ (prepared p n hash w a.1,a.2)
      (Last.real pm G (statement p n hash pm w a.1) τ (openings p pm w a.1))
  have split : E = src >>= after := by simp only [display,src,after,bind_assoc,pure_bind]
  have prior : Prod.snd <$> src = threeRead p n hash cyclic w σ := by
    simp only [src,threeRead,map_bind,map_pure,bind_pure]
  rw [split]
  refine (gated_rate _ _ (fun a => a.2.1 ≠ none) _ (1 - fee) ?_ ?_).trans ?_
  · rintro ⟨t,y⟩ hy
    obtain ⟨o,ho⟩ := Option.ne_none_iff_exists'.mp hy
    change y.1 = some o at ho
    unfold after next
    rw [ite_eq_left (show y.1.isSome = true by rw [ho]; rfl),prEvent_map]
    refine (prEvent_congr _ _ _ fun b => ?_).trans (last_rate p n hash pm w t τ x ok)
    cases h : b.1 <;> simp [release,ho,h]
  · rintro ⟨t,y⟩ hy
    have none' : y.1 = none := not_not.mp hy
    unfold after next
    rw [ite_eq_right (show ¬y.1.isSome = true by rw [none']; exact Bool.false_ne_true)]
    exact prEvent_eq_zero_of_forall_mem_support _ _ fun b hb => by
      rw [support_pure,Set.mem_singleton_iff] at hb
      rw [hb]
      simp [release,none']
  · have old := wallet_exact p n hash cyclic w x σ ok.original
    have rate : Pr{let y ← threeRead p n hash cyclic w σ}[y.1 ≠ none] = (1 - fee) ^ (N+1) :=
      (prEvent_congr_of_support _ _ _ fun y hy =>
        (release_iff p n hash cyclic w x σ ok.original hy).2.1).trans old
    rw [← prior,prEvent_map] at rate
    rw [rate,pow_succ _ (N+1)]

end DeviceBinding.SharpVec.WithPm.Show
