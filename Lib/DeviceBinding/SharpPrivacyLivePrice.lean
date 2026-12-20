-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpPrivacyList
import DeviceBinding.SharpHonestTimeoutPrice

/-! Exact timeout price on the sampled signing experiment. Only
supported nonces are priced. Signing refusal consumes no guesses.
A public list may vary with the installed parameters and nonce. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 440000
set_option maxRecDepth 8192
open ENNReal Session

namespace Supplied
open Sampled Honest.Online Timeout

variable {Raw : Type} (s : Scope) (R : Registration Raw) (i : Inputs Raw)
    [DecidableEq Address] (find : Books) (m t : ℕ)
local notation "K" => kernel find
local notation "ε" => timeoutFee m t

noncomputable def chargeAt : Price :=
  fun p n => timeoutFee (find p (s.range p) n (s.prior p)).card t

omit [DecidableEq Address] in
/-- An eligible input permits a successful response at exponent zero.
This establishes existence for the local law. The actual exponent
in the game remains uniform, including the refusal case. -/
theorem ready (k : BLSScalarˣ) (ok : good s R i (R.parameters k)) :
    ∃ w, Honest.Ready (R.parameters k) (s.range (R.parameters k)) w k := by
  let p := R.parameters k
  obtain ⟨v,hv⟩ := ok
  have E := refusal_iff p (s.range p) k (R.policy p) (i.raw p) (i.point p)
    (i.holder p) v (R.setup k) hv 0
  have ne : (k : BLSScalar) + 0 ≠ 0 := by simp
  obtain ⟨a,hs⟩ := Option.ne_none_iff_exists'.mp (mt E.mp ne)
  exact ⟨_,(Honest.ready_of_issue p (s.range p) k (R.policy p) (i.raw p)
    (i.point p) (i.holder p) v (R.setup k) hv 0 hs).2⟩

theorem local_exact (enough : Sufficient s R find m) (k : BLSScalarˣ) :
    LocalAt s R K t k := by
  let : MeasurableSpace (Option Full) := ⊤
  intro n hn w hw
  let p := R.parameters k
  let b := find p (s.range p) n (s.prior p)
  have E := Scoped.event p (s.range p) n s.hash R.cyclic (s.prior p) b w k hw (enough k n hn).2
  have F := (retry_cost p (s.range p) n s.hash R.cyclic (s.prior p) b w k E).2.2 t
  rw [tv,measureETVDist_comm]
  exact (F.2.trans F.1.symm).le

theorem rate_exact (ok : ∀ p, R.Installed p → good s R i p)
    (enough : Sufficient s R find m) (k : BLSScalarˣ) :
    RateAt s R K t (chargeAt s find t) k := by
  intro n hn
  let p := R.parameters k
  let b := find p (s.range p) n (s.prior p)
  obtain ⟨w,hw⟩ := ready s R i k (ok p (R.installed k))
  have E := Scoped.event p (s.range p) n s.hash R.cyclic (s.prior p) b w k hw (enough k n hn).2
  exact ((retry_cost p (s.range p) n s.hash R.cyclic (s.prior p) b w k E).2.2 t).1

open Keyed.Live
local notation "F" => Timeout.fee s R (chargeAt s find t)

/-- TV in both observations equals the actual public simulation timeout. -/
theorem live_exact (ok : ∀ p, R.Installed p → good s R i p)
    (enough : Sufficient s R find m) :
    tv ((fun z => includeReal (verifier s R z)) <$>
        R.sampled (R.replayHolder (plan s i))) (retained s R K t) = F ∧
    tv (some <$> coinReal s R i) (simulate s R K t) = F ∧
    Pr{let z ← retained s R K t}[z.2.2 = none] = F := by
  let : MeasurableSpace Retained := ⊤
  have E := (projected s R i).map includeReal
  rw [Functor.map_map] at E
  have price := rate_exact s R i find m t ok enough
  have closeAt := local_exact s R find m t enough
  refine ⟨?_,priced s R i K t _ ok closeAt price,
    retained_price s R K t _ price⟩
  rw [tv,measureETVDist_congr E EvalDistEq.rfl]
  exact joint_price s R i K t _ ok closeAt price

end Supplied
end DeviceBinding.SharpDate.Privacy
