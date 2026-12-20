-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.HonestPairPorts
import DeviceBinding.DateRecomputed
import DeviceBinding.DateRecomputedPS

/-! # The real BBS and PS attempts implement the two-read schedule

Each issuer-dependent digest is recomputed after the shared commitment
draw. We inspect the wallet's actual support. The BBS guard can stop
before any lookup or reject the response after both lookups. The PS
output retains both query addresses even before the verifier replay.
-/

namespace DeviceBinding.DateComparison.HonestPair

open AcceptedTranscript AcceptedTranscript.G2 Star Socket Socket.Credential BbsVectorPrivacy
open OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

variable {N L U D : ℕ} {Msg GT : Type}
    [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

section Bbs
open BbsDate.Config.Single (Table Coins Points Recipe)
open BbsDate.Config.Prepared (answers)
variable [DecidableEq GT] {C : BbsDate.Config L N Msg}
    (p : C.Single U) (w : Witness BLSScalar BlsG1 U N)
local notation "V" => BbsDate.setting (C.ports e) C.check
local notation "Trial" => BbsDate.Config.Single.Result L N Msg

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT] in
private theorem emitted (u : C.Prepared U) (a b : FieldWord)
    {o : BbsDate.Decorated (BbsDate.Packet L N Msg)} (h : u.emit a b = some o) :
    u.Valid (answers a b) ∧ o = (u.reply (answers a b),answers a b) := by
  unfold BbsDate.Config.Prepared.emit at h
  split at h
  · exact ⟨by assumption,(Option.some.inj h).symm⟩
  · contradiction

theorem bbsRun (reg : p.Registered) {x : BLSScalar} (ok : p.Admitted w x)
    (σ : Table) {z : Trial} (hz : z ∈ support (p.run w σ)) :
    Steps V σ z := by
  classical
  simp only [BbsDate.Config.Single.run,mem_support_bind_iff] at hz
  obtain ⟨u,_,t,_,hz⟩ := hz
  by_cases nz : u.1.1 ≠ 0 ∧ u.1.2 ≠ 0
  · let r : Nonzero BLSScalar × Nonzero BLSScalar := (⟨u.1.1,nz.1⟩,⟨u.1.2,nz.2⟩)
    let v := p.prepare w reg ok r u.2 t
    simp only [BbsDate.Config.Single.play,dite_eq_left nz,
      mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨⟨a,ρ⟩,ha,⟨b,τ⟩,hb,h⟩ := hz
    have out : z = (v.emit a b,τ) := by
      unfold v
      rw [BbsDate.Config.Single.prepared_output]
      exact h
    rw [out]
    refine Steps.both v.disjoint.symm ha hb ?_ ?_ ?_
    · intro o ho
      obtain ⟨_,rfl⟩ := emitted v a b ho
      exact (C.check_iff _).mpr v.checks
    · intro o ho
      obtain ⟨valid,rfl⟩ := emitted v a b ho
      exact bbsCore e v (answers a b) valid
    · intro o ho
      obtain ⟨_,rfl⟩ := emitted v a b ho
      exact bbsDate e v (answers a b)
  · simp only [BbsDate.Config.Single.play,dite_eq_right nz,
      support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact Steps.stop

variable (d : Recipe N) (σ : Table)

theorem bbsSteps (reg : ∀ v, (p.install v).Registered)
    {x : BLSScalar} (ok : p.Eligible w x)
    (z : Trial) (hz : z ∈ support (p.rebuilt w d σ)) : Steps V σ z := by
  rw [BbsDate.Config.Single.rebuilt,mem_support_bind_iff] at hz
  obtain ⟨r,_,hz⟩ := hz
  let u := p.route d (p.actual w r)
  have reg' (v : Points N) : (u.install v).Registered :=
    ⟨(reg v).layout,(reg v).bp,(reg v).pk,(reg v).raw,(reg v).nodup,(reg v).hidden⟩
  have ok' : u.Eligible w x := ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩
  unfold BbsDate.Config.Single.launch at hz
  split at hz
  · exact bbsRun e _ _ (reg' _) (u.reblind w x ok' r) σ hz
  · rw [support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact Steps.stop

/-- The count is only for prior core addresses. DATE reads can all hit. -/
theorem bbsBound (reg : ∀ v, (p.install v).Registered)
    {x : BLSScalar} (ok : p.Eligible w x)
    (prior : Finset BbsDate.Addresses) (cover : CoreCover p σ prior) :
    Pr{let z ← recorded V (p.rebuilt w d σ)}[z.2.1 ≠ some true] ≤
      (prior.card : ℝ≥0∞) / blsOrder + BbsDate.Config.Single.allowance U N :=
  (completeness V σ _ (bbsSteps e p w d σ reg ok)).2.2.trans_le
    (abort_rebuilt p w d σ ok prior cover)

end Bbs

section Ps
variable [DecidableEq (PSDate.Address GT L N D)] (C : PSDate.Config L N D Msg)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (w : PSDate.Holder L Msg) (nonce : PluginNonce) (d : PSDate.Config.Recipe L N)
    (σ : PSDate.Config.Table GT L N D)
local notation "V" => C.setting e
local notation "W" => C.rebuilt e cyclic w nonce d σ

theorem psParts (ok : C.Valid w e)
    {z : PSDate.Config.Result GT L N D Msg} (hz : z ∈ support W) :
    Steps V σ (packetOf z) ∧
    ∃ o, z.1 = some o ∧ o.1.1.issuer = w.key ∧ o.1.1.nonce = nonce ∧
      o.1.1.disclosed = w.record ∘ C.rev ∧
      o.1.1.digest = d o.1.1.issuer C.context o.1.1.nonce o.1.1.commitments ∧
      ∀ i, (V).hashOf i o.1 = o.2 i := by
  rw [PSDate.Config.rebuilt,support_map] at hz
  obtain ⟨q,hq,rfl⟩ := hz
  simp only [PSDate.Config.readPacket,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff] at hq
  obtain ⟨t,_,⟨a,ρ⟩,ha,⟨b,τ⟩,hb,rfl⟩ := hq
  let g := d w.key C.context nonce (C.vector w t.opening)
  let ω := PSDate.Config.words a b
  have left := psCore e C cyclic w nonce g t ω ok
  have right := psDate e C cyclic w nonce g t ω ok
  constructor
  · refine Steps.both (C.distinct_queries e cyclic w nonce g t).symm ha hb
      (fun _ _ => rfl) ?_ ?_
    · intro o ho
      cases Option.some.inj ho
      exact left
    · intro o ho
      cases Option.some.inj ho
      exact right
  · refine ⟨_,rfl,rfl,rfl,rfl,rfl,fun i => ?_⟩
    fin_cases i
    · exact left.address
    · exact right.address

theorem psSteps (ok : C.Valid w e) :
    ∀ z ∈ support (packetOf <$> W), Steps V σ z := by
  intro z h
  rw [support_map] at h
  obtain ⟨q,hq,rfl⟩ := h
  exact (psParts e C cyclic w nonce d σ ok hq).1

theorem psBound (ok : C.Valid w e) :
    Pr{let z ← recorded V (packetOf <$> W)}[z.2.1 ≠ some true] = 0 := by
  rw [(completeness V σ _ (psSteps e C cyclic w nonce d σ ok)).2.2,prEvent_map]
  apply (prEvent_eq_zero_iff _ _).mpr
  intro z h
  obtain ⟨o,ho,_⟩ := (psParts e C cyclic w nonce d σ ok h).2
  simp [packetOf,ho]

end Ps
end DeviceBinding.DateComparison.HonestPair
