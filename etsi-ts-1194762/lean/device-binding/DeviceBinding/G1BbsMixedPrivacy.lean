-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2BbsWideSampler

/-! # Registered full-vector BBS privacy on the mixed cache -/

namespace DeviceBinding.AcceptedTranscript.G2

open BbsVectorPrivacy CanonicalFourSlot OracleComp OracleSpec ENNReal MeasureTheory Socket

set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {Tom : Type} {cfg : TransferConfig}

/-- The native BBS relation and the additional fields serialized by slot zero.
This input contains the common commitments and publicly disclosed messages. -/
structure BbsPublic (L N U : Nat) where
  request : BbsPortRequest L N
  statement : Statement BLSScalar BlsG1 BlsG2 U N
  disclosed : Fin L → Option BLSScalar
  domain : BLSScalar

namespace BbsPublic

variable (p : BbsPublic L N U) {Device : Type}

def fields (a : Announcements BlsG1 N) : BbsPortStatement L N :=
  ⟨p.disclosed, a.Abar, a.Bbar, a.D, p.statement.commitments, p.domain⟩

/-- Use the full ordered vector and the same logical slot-zero prefix as the wallet. -/
def key (a : Announcements BlsG1 N) : Key :=
  scalarKey 0 (bbsPortPayload p.request (p.fields a) (firstPort a))

private noncomputable def program (cache : Socket.Cache Key (FieldWord × Device))
    (reply : FieldWord × Device)
    (attempt : Option (Announcements BlsG1 N) × Option (Masks BLSScalar U N)) :
    Option (BbsStageOutput L N) × Socket.Cache Key (FieldWord × Device) :=
  match attempt.1 with
  | none => (none, cache)
  | some a =>
    (attempt.2.map (fun z => (p.fields a, responseProof (scalarAnswer reply.1) z)),
      Function.update cache (p.key a) (some reply))

variable [SampleableType Device]

/-- Draw the actual raw mixed reply, simulate all BBS announcements and
responses, and install the raw reply at the reconstructed address. A zero
randomizer adds no entry, whereas a response abort retains the entered reply. -/
noncomputable def freshSim (base : Nonzero BlsG1) (issuerExponent : BLSScalar) :
    ScalarRun Device (Option (BbsStageOutput L N)) := fun cache => do
  let reply ← $ᵗ (FieldWord × Device)
  p.program cache reply <$> rawLocalSim p.statement base issuerExponent (scalarAnswer reply.1)

/-- Match the holder's public early rejection of identity commitments. -/
noncomputable def stageSim (base : Nonzero BlsG1) (issuerExponent : BLSScalar) :
    ScalarRun Device (Option (BbsStageOutput L N)) := by
  classical
  exact if ∀ j, p.statement.commitments j ≠ 0 then p.freshSim base issuerExponent else pure none

/-- Every simulator outcome preserves every address outside the registered
BBS slot, including outcomes that abort after entering that slot. -/
theorem freshSim_preserves_other (base : Nonzero BlsG1) (x : BLSScalar)
    (cache : Socket.Cache Key (FieldWord × Device)) (key : Key)
    (outside : ∀ payload, key ≠ scalarKey 0 payload)
    {out : Option (BbsStageOutput L N) × Socket.Cache Key (FieldWord × Device)}
    (supported : out ∈ support ((p.freshSim base x).run cache)) :
    out.2 key = cache key := by
  change out ∈ support (($ᵗ (FieldWord × Device)) >>= _) at supported
  obtain ⟨reply, _, hs⟩ := (mem_support_bind_iff _ _ _).mp supported
  rw [support_map] at hs
  obtain ⟨attempt, _, rfl⟩ := hs
  cases entered : attempt.1 with
  | none => simp [program, entered]
  | some a =>
    simp only [program, entered]
    exact Function.update_of_ne (show key ≠ p.key a from outside _) _ _

/-- The public identity check also preserves every address outside slot zero. -/
theorem stageSim_preserves_other (base : Nonzero BlsG1) (x : BLSScalar)
    (cache : Socket.Cache Key (FieldWord × Device)) (key : Key)
    (outside : ∀ payload, key ≠ scalarKey 0 payload)
    {out : Option (BbsStageOutput L N) × Socket.Cache Key (FieldWord × Device)}
    (supported : out ∈ support ((p.stageSim base x).run cache)) :
    out.2 key = cache key := by
  classical
  by_cases commit : ∀ j, p.statement.commitments j ≠ 0
  · exact p.freshSim_preserves_other base x cache key outside (by
      simpa only [stageSim, ite_eq_left commit] using supported)
  · simp only [stageSim, ite_eq_right commit, StateT.run_pure, support_pure, Set.mem_singleton_iff] at supported
    rw [supported]

end BbsPublic

namespace FourEntryHolderConfig

variable (h : FourEntryHolderConfig L N U k Tom cfg)

/-- Take precisely the public fields used by the registered holder at slot zero. -/
def bbsPublic : BbsPublic L N U :=
  ⟨h.request, h.bbsStatement, h.issued.disclosed, h.issued.domain⟩

/-- The holder's existing public Pedersen base can be used to sample
independent nonzero BBS points. -/
def bbsSimulationBase : Nonzero BlsG1 :=
  ⟨h.request.pedersen.Y1, fun hz => by
    have eq : (0 : BLSScalar) = 1 := h.dateCyclic.injective (by simp [hz])
    exact zero_ne_one eq⟩

private theorem bbsTape_fresh_reply (cache : h.Cache)
    (fresh : ∀ a, cache (h.bbsPublic.key a) = none) (tape : AttemptTape BLSScalar U N) :
    (h.bbsAttemptWithTape tape).run cache =ᵈ (($ᵗ (FieldWord × h.DeviceReply)) >>= fun reply =>
      pure (h.bbsPublic.program cache reply (rawAttemptAtTape h.bbsStatement h.bbsWitness (scalarAnswer reply.1) tape))) := by
  classical
  by_cases ok : tape.1.1 ≠ 0 ∧ tape.1.2 ≠ 0
  · let r : Nonzero BLSScalar × Nonzero BLSScalar := (⟨tape.1.1, ok.1⟩, ⟨tape.1.2, ok.2⟩)
    let a := first h.bbsStatement h.bbsWitness r tape.2
    simp only [bbsAttemptWithTape, dite_eq_left ok, bbsAttemptFromCoins, StateT.run_bind, StateT.run_pure]
    have keyEq : bbsAttemptKey h.request h.bbsStatement h.bbsWitness h.bbsBuilder (r, tape.2) =
        h.bbsPublic.key a := rfl
    rw [keyEq, roStep_run_fresh _ _ (fresh a), bind_map_left]
    refine EvalDistEq.rfl.bind fun reply => ?_
    simp only [rawAttemptAtTape, dite_eq_left ok, BbsPublic.program]
    change (pure ((if ValidResponse h.bbsStatement a (scalarAnswer reply.1)
      (respond h.bbsWitness r (scalarAnswer reply.1) tape.2) then
        some (h.bbsPublic.fields a, responseProof (scalarAnswer reply.1)
          (respond h.bbsWitness r (scalarAnswer reply.1) tape.2)) else none),
      Function.update cache (h.bbsPublic.key a) (some reply)) : ProbComp _) =ᵈ _
    split <;> simp_all <;> rfl
  · simp only [bbsAttemptWithTape, dite_eq_right ok, StateT.run_pure, rawAttemptAtTape, BbsPublic.program]
    exact (EvalDistEq.bind_const _ _).symm

private theorem bbsAttempt_fresh_raw (cache : h.Cache)
    (fresh : ∀ a, cache (h.bbsPublic.key a) = none) :
    h.bbsAttempt.run cache =ᵈ (($ᵗ (FieldWord × h.DeviceReply)) >>= fun reply =>
      h.bbsPublic.program cache reply <$>
        rawAttemptAt h.bbsStatement h.bbsWitness (scalarAnswer reply.1)) := by
  refine (h.bbsAttempt_uniformTape cache).symm.trans ?_
  refine (EvalDistEq.rfl.bind (h.bbsTape_fresh_reply cache fresh)).trans ?_
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.rfl.bind fun reply => ?_
  have hlaw := (rawAttemptAt_eager_eq h.bbsStatement h.bbsWitness (scalarAnswer reply.1)).map
    (h.bbsPublic.program cache reply)
  simpa only [map_eq_bind_pure_comp, Function.comp_def, bind_assoc, pure_bind] using hlaw.symm

include h in
/-- Bijective scalar multiplication against one public base implies the
same law for every nonzero point in the registered subgroup. -/
theorem bbsPoint_cyclic (y : Nonzero BlsG1) :
    Function.Bijective (fun r : BLSScalar => r • y.val) := by
  obtain ⟨s, hs⟩ := h.dateCyclic.surjective y.val
  have hn : s ≠ 0 := by
    intro hz
    apply y.property
    simpa only [hz, zero_smul] using hs.symm
  have law := h.dateCyclic.comp (Equiv.mulRight₀ s hn).bijective
  simpa only [Function.comp_def, Equiv.mulRight₀_apply, mul_smul, hs] using law

/-- Exact simulation of the actual first attempt on any cache fresh at the
possible registered BBS addresses. The reply projection is precisely the
registered reduction of the 48-octet word. -/
theorem bbsAttempt_fresh_sim (base : Nonzero BlsG1) (x : BLSScalar)
    (rel : Related h.bbsStatement x h.bbsWitness) (cache : h.Cache)
    (fresh : ∀ a, cache (h.bbsPublic.key a) = none) :
    h.bbsAttempt.run cache =ᵈ (h.bbsPublic.freshSim base x).run cache := by
  refine (h.bbsAttempt_fresh_raw cache fresh).trans ?_
  apply EvalDistEq.rfl.bind
  intro reply
  exact (rawAttemptAt_sim h.bbsStatement h.bbsWitness base x (scalarAnswer reply.1) rel h.bbsPoint_cyclic).map
    (h.bbsPublic.program cache reply)

/-- Compare retries with a reference first attempt, charging its abort probability once. -/
theorem firstOrRetry_first_tv {A Device : Type}
    (wide uniform : ScalarRun Device (Option A)) (retries : Nat)
    (cache : Socket.Cache Key (FieldWord × Device)) (samplerLoss : ℝ≥0∞)
    (sampler : let : MeasurableSpace (Option A × Socket.Cache Key (FieldWord × Device)) := ⊤
      measureETVDist (wide.run cache) (uniform.run cache) ≤ samplerLoss) :
    let : MeasurableSpace (Option A × Socket.Cache Key (FieldWord × Device)) := ⊤
    measureETVDist ((firstOrRetry wide retries).run cache) (uniform.run cache) ≤
      samplerLoss + Pr{let z ← uniform.run cache}[z.1 = none] := by
  let : MeasurableSpace (Option A × Socket.Cache Key (FieldWord × Device)) := ⊤
  cases retries with
  | zero => exact sampler.trans (by simp)
  | succ n =>
    let continuation (z : Option A × Socket.Cache Key (FieldWord × Device)) :=
      match z.1 with
      | none => (firstOrRetry wide n).run z.2
      | some a => pure (some a, z.2)
    change measureETVDist (wide.run cache >>= continuation) (uniform.run cache) ≤ _
    have replaced := (measureETVDist_bind_le (wide.run cache) (uniform.run cache)
      continuation Measurable.of_discrete).trans sampler
    have cut := measureETVDist_bind_bind_le_of_bad (uniform.run cache) continuation pure
      Measurable.of_discrete Measurable.of_discrete (bad := {z | z.1 = none}) MeasurableSet.of_discrete 0
      (ae_of_all _ fun z hz => by
        have good : z.1 ≠ none := hz
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp good
        have eq : continuation z = pure z := by
          cases z
          simp_all [continuation]
        simp [eq, measureETVDist_self])
    rw [bind_pure, zero_mul, add_zero, ← prEvent_eq_evalDist _ _ Measurable.of_discrete] at cut
    exact (measureETVDist_triangle _ (uniform.run cache >>= continuation) _).trans (add_le_add replaced cut)

/-- The honest wide holder pays for replacing the first attempt tape and
the probability that this first attempt would require another attempt. -/
noncomputable def bbsFreshSimulationLoss (U N : Nat) : ℝ≥0∞ :=
  bbsAttemptSamplerLoss U N + bbsFirstAttemptLoss U N

/-- Compare the actual capped wide holder with the public simulator. The
coupling can diverge on a first-attempt abort, so it does not need a cache
freshness assumption for later retry addresses. -/
theorem bbsWideStage_empty_sim_tv (base : Nonzero BlsG1) (x : BLSScalar)
    (rel : Related h.bbsStatement x h.bbsWitness)
    (commit : ∀ j, h.bbsStatement.commitments j ≠ 0) :
    let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
    measureETVDist (h.bbsWideStage.run (fun _ => none))
      ((h.bbsPublic.freshSim base x).run (fun _ => none)) ≤ bbsFreshSimulationLoss U N := by
  let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
  classical
  change measureETVDist (h.bbsWideStage.run (fun _ => none))
    ((h.bbsPublic.freshSim base x).run (fun _ => none)) ≤ bbsFreshSimulationLoss U N
  have wide : h.bbsWideStage = firstOrRetry h.bbsWideAttempt h.bbsRetries := ite_eq_left commit
  rw [wide, ← Socket.measureETVDist_congr EvalDistEq.rfl
    (h.bbsAttempt_fresh_sim base x rel (fun _ => none) (fun _ => rfl))]
  refine (firstOrRetry_first_tv h.bbsWideAttempt h.bbsAttempt h.bbsRetries
    (fun _ => none) _ (h.bbsWideAttempt_tv _)).trans ?_
  exact add_le_add le_rfl (h.bbsAttempt_empty_abort_le x rel commit)

/-- Compare the actual capped uniform-field holder with the same simulator. -/
theorem bbsStage_empty_sim_tv (base : Nonzero BlsG1) (x : BLSScalar)
    (rel : Related h.bbsStatement x h.bbsWitness)
    (commit : ∀ j, h.bbsStatement.commitments j ≠ 0) :
    let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
    measureETVDist (h.bbsStage.run (fun _ => none))
      ((h.bbsPublic.freshSim base x).run (fun _ => none)) ≤ bbsFirstAttemptLoss U N := by
  let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
  classical
  change measureETVDist (h.bbsStage.run (fun _ => none))
    ((h.bbsPublic.freshSim base x).run (fun _ => none)) ≤ bbsFirstAttemptLoss U N
  have uniform : h.bbsStage = firstOrRetry h.bbsAttempt h.bbsRetries := ite_eq_left commit
  rw [uniform, ← Socket.measureETVDist_congr EvalDistEq.rfl
    (h.bbsAttempt_fresh_sim base x rel (fun _ => none) (fun _ => rfl))]
  have zeroTV : measureETVDist (h.bbsAttempt.run (fun _ => none)) (h.bbsAttempt.run (fun _ => none)) ≤ 0 := by
    rw [measureETVDist_self]
  have law := firstOrRetry_first_tv h.bbsAttempt h.bbsAttempt h.bbsRetries
    (fun _ => none) 0 zeroTV
  rw [zero_add] at law
  exact law.trans (h.bbsAttempt_empty_abort_le x rel commit)

/-- The identity branch has exact agreement and needs no valid BBS witness.
On the other branch the simulator depends only on the common public input,
the public base and the issuer exponent. -/
theorem bbsWideStage_empty_stageSim_tv (base : Nonzero BlsG1) (x : BLSScalar)
    (rel : (∀ j, h.bbsStatement.commitments j ≠ 0) → Related h.bbsStatement x h.bbsWitness) :
    let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
    measureETVDist (h.bbsWideStage.run (fun _ => none))
      ((h.bbsPublic.stageSim base x).run (fun _ => none)) ≤ bbsFreshSimulationLoss U N := by
  let : MeasurableSpace (Option (BbsStageOutput L N) × h.Cache) := ⊤
  classical
  change measureETVDist (h.bbsWideStage.run (fun _ => none))
    ((h.bbsPublic.stageSim base x).run (fun _ => none)) ≤ bbsFreshSimulationLoss U N
  by_cases commit : ∀ j, h.bbsStatement.commitments j ≠ 0
  · have sim : h.bbsPublic.stageSim (Device := h.DeviceReply) base x = h.bbsPublic.freshSim base x :=
      ite_eq_left commit
    rw [sim]
    exact h.bbsWideStage_empty_sim_tv base x (rel commit) commit
  · have wide : h.bbsWideStage = pure none := ite_eq_right commit
    have sim : h.bbsPublic.stageSim (Device := h.DeviceReply) base x = pure none := ite_eq_right commit
    rw [wide, sim, measureETVDist_self]
    exact zero_le

end FourEntryHolderConfig
end DeviceBinding.AcceptedTranscript.G2
