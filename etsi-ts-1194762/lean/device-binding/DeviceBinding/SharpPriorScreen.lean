-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPriorDistance
import DeviceBinding.SharpPrivacyIssued

/-! Embedding a real view into the output with a separate timeout preserves its distance. Forced refusals keep the actual ordered attempts and require no simulation premise. -/

namespace DeviceBinding.SharpDate.Honest.Online.Common.Prior
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
open Privacy.Sampled (Scope Inputs good)
open ENNReal Session
set_option exponentiation.threshold 1024
set_option maxHeartbeats 850000
set_option maxRecDepth 8192


variable {Raw : Type}

def forgetTimeout (z : Capped.Shown Raw) : View Raw :=
  (z.1,z.2.bind fun w => w.2.map (Prod.mk w.1))

theorem forget_embed (z : View Raw) : forgetTimeout (Capped.embed z) = z := by
  rcases z with ⟨_,(_|⟨_,_⟩)⟩ <;> rfl

theorem embed_tv (X Y : ProbComp (View Raw)) :
    tv (Capped.embed <$> X) (Capped.embed <$> Y) = tv X Y := by
  refine le_antisymm (Independent.distance_map _ _ _) ?_
  have h := Independent.distance_map forgetTimeout (Capped.embed <$> X) (Capped.embed <$> Y)
  have he : (fun a : View Raw => forgetTimeout (Capped.embed a)) = id :=
    funext forget_embed
  simp only [Functor.map_map,he,id_map] at h
  exact h

section Fixed
variable (p : Parameters) (d : Request) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (x : BLSScalar) (policy : Policy Raw) (i j : Holder Raw)
    (nonce : ProbComp PluginNonce) (initial : Table)
    (K : Privacy.Timeout.Kernel) (t : ℕ) [DecidableEq Address] (side : Bool)

theorem forced_exact (blocked : ∀ e f, issue p x policy i.raw i.point e = none ∨
    issue p x policy j.raw j.point f = none) :
    Capped.embed <$> real p d hash cyclic x policy i j nonce initial side =
      Capped.issued p d hash cyclic x policy i j nonce initial K t := by
  rw [real_law,Capped.issued_law,map_bind]
  refine bind_congr fun e => ?_
  rw [map_bind]
  refine bind_congr fun f => ?_
  rw [refusal p d hash cyclic x policy i j nonce initial side e f (blocked e f),
    Capped.no_show p d hash cyclic x policy i j nonce initial K t e f (blocked e f),map_pure]
  rfl

end Fixed

open Eligibility (AdmittedWhenSignable BothSignable forced)
variable [DecidableEq Address] (s : Scope) (R : Registration Raw) (i j : Inputs Raw)
    (K : Privacy.Timeout.Kernel) (t : ℕ) (ε : ℝ≥0∞) (side : Bool)

theorem ordinary_bound (ok : AdmittedWhenSignable R i j s)
    (close : ∀ k, BothSignable R i j (R.parameters k) → Privacy.Timeout.CloseAt s R K t ε k) :
    tv (Capped.embed <$> sampled s R i j side) (Capped.simulate s R i j K t) ≤ ε := by
  rw [sampled_law,map_bind,Capped.simulate]
  refine (weighted keys keys _ _ (fun _ => ε) ?_).trans ?_
  · intro k _
    let p := R.parameters k
    by_cases h : BothSignable R i j p
    · obtain ⟨left,right⟩ := ok p (R.installed k) h
      exact Capped.fixed_bound p (s.range p) s.hash R.cyclic k (R.policy p)
        (holderAt i p) (holderAt j p) (s.nonce p) (s.prior p) K t side ε
        (R.setup k) left right (close k h)
    · unfold atKey
      dsimp only
      rw [forced_exact p (s.range p) s.hash R.cyclic k (R.policy p) (holderAt i p)
        (holderAt j p) (s.nonce p) (s.prior p) K t side (forced p R i j k h),same]
      exact zero_le
  · rw [same,zero_add]
    exact average_le _ _ fun _ _ => le_rfl

end DeviceBinding.SharpDate.Honest.Online.Common.Prior
