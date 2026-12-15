-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.BbsDatePrior
import DeviceBinding.PSDatePrior

/-! # A shared preparation rule for credential proof and DATE

Fix all older public state before drawing the fresh commitment coins.
The new request digest may be any public function of those commitments
and the registered issuer inputs. The prior cover must apply across
all possible new values. Both continuations return the complete cache.
The comparison never conditions the oracle on a successful run. -/

namespace DeviceBinding.DatePreparation
open Star Socket Socket.Credential AcceptedTranscript
open OracleComp OracleSpec ENNReal MeasureTheory
set_option maxHeartbeats 1600000

/-- Each address identifies at most one value of a public projection.
Charge its mass only once, regardless of which role makes the read. -/
theorem onePoint {Ω A V P : Type} (coins : ProbComp Ω) (actual : Ω → V)
    (observe : V → P) (names : A → V → Prop) (δ : ℝ≥0∞)
    (small : ∀ p, Pr{let r ← coins}[observe (actual r) = p] ≤ δ)
    (unique : ∀ a v w, names a v → names a w → observe v = observe w) (a : A) :
    Pr{let r ← coins}[names a (actual r)] ≤ δ := by
  by_cases h : ∃ v, names a v
  · obtain ⟨v,hv⟩ := h
    exact (prEvent_mono _ _ (fun r => observe (actual r) = observe v)
      (fun r hr => unique a _ _ hr hv)).trans (small _)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun _ hr => h ⟨_,hr⟩)).trans_le zero_le

/-- A common law on all outcomes, including pre-read and post-read aborts.
The fresh-case premise is on the continuation after *fixing* preparation.
An averaged one-presentation theorem at each fixed digest is insufficient. -/
theorem prepared {Ω V A Y : Type}
    (coins : ProbComp Ω) (actual : Ω → V) (front : ProbComp V)
    (real : Ω → ProbComp Y) (sim : V → ProbComp Y)
    (prior : Finset A) (names : A → V → Prop) (δ : ℝ≥0∞)
    (hide : actual <$> coins =ᵈ front)
    (small : ∀ a, Pr{let r ← coins}[names a (actual r)] ≤ δ)
    (clear : ∀ r, (∀ a ∈ prior, ¬ names a (actual r)) → real r =ᵈ sim (actual r)) :
    Session.tv (coins >>= real) (front >>= sim) ≤ (prior.card : ℝ≥0∞) * δ := by
  classical
  let : MeasurableSpace Ω := ⊤
  let : MeasurableSpace Y := ⊤
  let bad : Set Ω := {r | ∃ a ∈ prior, names a (actual r)}
  have h := hide.bind_left sim
  rw [bind_map_left] at h
  unfold Session.tv
  rw [measureETVDist_congr EvalDistEq.rfl h.symm]
  refine (measureETVDist_bind_bind_le_of_bad coins real (fun r => sim (actual r))
    Measurable.of_discrete Measurable.of_discrete (bad := bad) MeasurableSet.of_discrete
    0 (ae_of_all _ fun r hr => ?_)).trans ?_
  · rw [measureETVDist_congr (clear r (fun a ha h => hr ⟨a,ha,h⟩)) EvalDistEq.rfl,
      measureETVDist_self]
  · rw [zero_mul,add_zero,← prEvent_eq_evalDist coins
      (fun r => ∃ a ∈ prior, names a (actual r)) Measurable.of_discrete]
    exact prEvent_exists_finset_le_card_mul _ _ _ (fun a _ => small a)

end DeviceBinding.DatePreparation

namespace DeviceBinding.BbsDate.Config.Single
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
set_option maxHeartbeats 2000000
variable {N L U : ℕ} {Msg : Type} {C : Config L N Msg} (p : C.Single U)
    (w : Witness BLSScalar BlsG1 U N)
local notation "Trial" => Result L N Msg

/-- Recompute the DATE input after reblinding. The BBS header still
uses the registered request and nonce. The recipe is a pure public
function. This is no claim of an Annex encoder or a shared hash call. -/
abbrev Recipe (N : ℕ) := BlsG2 → Octets → PluginNonce → Points N → BindingDigest

def route (d : Recipe N) (v : Points N) : C.Single U :=
  {p with digest := d C.issuer.point C.context p.ds.nonce v}

def named (d : Recipe N) (a : Addresses) (v : Points N) : Prop :=
  (p.route d v).Names a (v C.date.position)

noncomputable def rebuilt (d : Recipe N) (σ : Table) : ProbComp Trial :=
  ($ᵗ (Coins N)) >>= fun r => (p.route d (p.actual w r)).launch w σ r

noncomputable def rebuildSim (d : Recipe N) (t : IssuerSample BlsG1) (σ : Table) :
    ProbComp Trial :=
  (dummy (C := C) <$> ($ᵗ (Coins N))) >>= fun v => (p.route d v).launchSim t σ v

theorem rebuilt_constant (σ : Table) :
    p.rebuilt w (fun _ _ _ _ => p.digest) σ = p.wallet w σ := rfl

theorem rebuilt_privacy (x : BLSScalar) (ok : p.Eligible w x)
    (t : IssuerSample BlsG1) (ht : t.Valid x) (d : Recipe N) (σ : Table)
    (prior : Finset Addresses)
    (cover : ∀ a v, p.named d a v → (σ a).isSome → a ∈ prior) :
    Credential.Session.tv (p.rebuilt w d σ) (p.rebuildSim d t σ) ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  rw [div_eq_mul_inv]
  refine DatePreparation.prepared ($ᵗ (Coins N)) (p.actual w) _
    (fun r => (p.route d (p.actual w r)).launch w σ r)
    (fun v => (p.route d v).launchSim t σ v) prior (p.named d) _
    (p.commitment_hiding w) ?_ ?_
  · exact DatePreparation.onePoint _ _ (fun v => v C.date.position) _ _
      (p.point_le w C.date.position)
      (fun _ _ _ h g => ((p.route d _).identifies h g).2.1)
  · intro r hr
    refine (p.route d (p.actual w r)).uncached w x ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩ t ht σ r ?_
    intro a ha
    by_cases h : σ a = none
    · exact h
    · exact (hr a (cover a _ ha (Option.isSome_iff_ne_none.mpr h)) ha).elim

end DeviceBinding.BbsDate.Config.Single
