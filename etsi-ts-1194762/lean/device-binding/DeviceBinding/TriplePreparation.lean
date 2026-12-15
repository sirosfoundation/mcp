-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DateRecomputed
import DeviceBinding.BbsDatePmPrivacy

/-! # Public preparation of BBS, DATE and polynomial pseudonym

The common request digest is computed after reblinding. Each old address
fixes one point even when the digest changes with the vector. The cover
uses the actual route for every possible new vector. One old address is
charged once, including where both predicates use a common coordinate.
The simulator uses a valid issuer sample. -/

namespace DeviceBinding.BbsDatePm.Config
open AcceptedTranscript AcceptedTranscript.G2 Star Socket BbsVectorPrivacy
open OracleComp OracleSpec ENNReal
open BbsDate.Config.Single
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N U k : ℕ} {Msg : Type} (C : Config L N k Msg)
  (p : C.toConfig.Single U) (w : Witness BLSScalar BlsG1 U N)
  (d : Recipe N) (count : 1 ≤ k) (direct : Bool)
local notation "Trial" => View L N k Msg

def named (a : Addresses) (v : Points N) := C.Names (p.route d v) a v

def covered (τ : State) (prior : Finset Addresses) : Prop :=
  ∀ a v, C.named p d a v → (cache τ a).isSome → a ∈ prior

noncomputable def rebuilt (τ : State) : ProbComp Trial :=
  ($ᵗ (Coins N)) >>= fun r => C.launchAll (p.route d (p.actual w r)) w count direct τ r

noncomputable def publicRun (aux : IssuerSample BlsG1) (ny : BlsG1) (τ : State) :
    ProbComp Trial :=
  (dummy (C := C.toConfig) <$> ($ᵗ (Coins N))) >>= fun v =>
    C.guarded (p.route d v) count direct aux ny τ v

theorem fixedDigest (τ : State) :
    C.rebuilt p w (fun _ _ _ _ => p.digest) count direct τ =
      C.attempt p w (C.sampler count direct) τ :=
  (C.unroll p w count direct τ).symm

theorem publicPrivacy (x : BLSScalar) (ok : p.Eligible w x) (seed : C.ValidSeed p w)
    (aux : IssuerSample BlsG1) (valid : aux.Valid x)
    (τ : State) (prior : Finset Addresses) (cover : C.covered p d τ prior) :
    Credential.Session.tv (C.rebuilt p w d count direct τ)
      (C.publicRun p d count direct aux (C.nym p w) τ) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  rw [div_eq_mul_inv]
  refine DatePreparation.prepared ($ᵗ (Coins N)) (p.actual w) _
    (fun r => C.launchAll (p.route d (p.actual w r)) w count direct τ r)
    (fun v => C.guarded (p.route d v) count direct aux (C.nym p w) τ v)
    prior (C.named p d) _ (p.commitment_hiding w) ?_ ?_
  · intro a
    let j : Fin k := ⟨0,count⟩
    exact DatePreparation.onePoint _ _ (fun v => v (C.coordinate j a)) (fun _ => C.named p d a) _
      (p.point_le w (C.coordinate j a))
      (fun _ y v h g => (C.identifies (p.route d y) (q := p.route d v) j (a := a) h g).2) a
  · intro r hr
    let u := p.route d (p.actual w r)
    have clear : C.Clear u τ (p.actual w r) := by
      intro a ha
      by_contra busy
      exact hr a (cover _ _ ha (Option.isSome_iff_ne_none.mpr busy)) ha
    unfold guarded
    rw [ite_eq_left clear]
    exact C.fresh u w count direct x ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩
      ⟨seed.count,seed.op,seed.bp,seed.nz,seed.diff,seed.nonzero⟩ aux valid τ r clear

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (reg : ∀ v, (p.install v).Registered) (x : BLSScalar)
  (ok : p.Eligible w x) (seed : C.ValidSeed p w) (τ : State)

noncomputable def prepared : ProbComp (Coins N × Result L N Msg) := do
  let r ← $ᵗ (Coins N)
  let a ← (p.route d (p.actual w r)).launch w τ.1 r
  pure (r,a)

theorem forgetPrepared : Prod.snd <$> C.prepared p w d τ = p.rebuilt w d τ.1 := by
  simp only [prepared,map_bind,map_pure,bind_pure,BbsDate.Config.Single.rebuilt]

theorem splitPrepared :
    C.rebuilt p w d count direct τ = (do
      let u ← C.prepared p w d τ
      let m ← C.sampler count direct
      C.finish (p.route d (p.actual w u.1)) (opened w u.1) τ.2 u.2 m) := by
  simp only [rebuilt,launchAll,prepared,bind_assoc,pure_bind]

include reg ok seed

theorem verifyPrepared {u : Coins N × Result L N Msg} (hu : u ∈ support (C.prepared p w d τ))
    (m : Pseudonym.Openings BLSScalar k) {z : Trial}
    (hz : z ∈ support (C.finish (p.route d (p.actual w u.1)) (opened w u.1) τ.2 u.2 m)) :
    (∀ i a, cache τ i = some a → cache z.2 i = some a) ∧
    (C.Verified e z ↔ u.2.1 ≠ none ∧ C.keep m = true) ∧
    (z.1 ≠ none → C.Verified e z) := by
  simp only [prepared,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hu
  obtain ⟨r,hr,v,hv,rfl⟩ := hu
  let q := p.route d (p.actual w r)
  have rg (a : Points N) : (q.install a).Registered :=
    ⟨(reg a).layout,(reg a).bp,(reg a).pk,(reg a).raw,(reg a).nodup,(reg a).hidden⟩
  have supp : (r,v) ∈ support (C.prefixRun q w τ.1) := by
    simp only [prefixRun,mem_support_bind_iff,support_pure,Set.mem_singleton_iff]
    exact ⟨r,hr,v,hv,rfl⟩
  exact C.finish_ok q w e rg x ⟨ok.issued,ok.pedersen,ok.lo,ok.hi⟩
    ⟨seed.count,seed.op,seed.bp,seed.nz,seed.diff,seed.nonzero⟩ τ supp m hz

theorem preparedBound (prior : Finset BbsDate.Addresses)
    (cover : DateComparison.CoreCover p τ.1 prior) :
    Pr{let z ← C.rebuilt p w d count direct τ}[¬ C.Verified e z] ≤
      (prior.card : ℝ≥0∞) / blsOrder + allowance U N +
        Pr{let m ← C.sampler count direct}[C.keep m ≠ true] := by
  classical
  rw [C.splitPrepared]
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (fun u => u.2.1 = none) _ (ε := Pr{let m ← C.sampler count direct}[C.keep m ≠ true])
    ?_).trans (add_le_add ?_ le_rfl)
  · intro u hu pair
    refine (prEvent_bind_le_prEvent_add_of_support _ _
      (fun m => C.keep m ≠ true) _ (ε := 0) ?_).trans (add_zero _).le
    intro m _ good
    exact (prEvent_eq_zero_iff _ _).mpr (fun z hz bad =>
      bad ((C.verifyPrepared p w d e reg x ok seed τ hu m hz).2.1.mpr
        ⟨pair,not_not.mp good⟩)) |>.le
  · have H := DateComparison.abort_rebuilt p w d τ.1 ok prior cover
    rw [← C.forgetPrepared p w d τ,prEvent_map] at H
    exact H

end DeviceBinding.BbsDatePm.Config
