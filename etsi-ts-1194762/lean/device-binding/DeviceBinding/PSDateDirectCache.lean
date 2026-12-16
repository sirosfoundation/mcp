-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.DateSelectedView
import DeviceBinding.DateRecomputedPS
import DeviceBinding.DateObserved

/-! # Direct PS and DATE with a pre-existing public table

Use the real single-issuance prefix. It makes no oracle reads, so a
fixed prior table can be supplied before either presentation lookup.
The template tape selects a client for the prefix only. The wallet
draws fresh coins after receiving the issuer reply and nonce.

The prior experiment is an explicit continuation of that prefix.
At empty the public view agrees in law with the original online game.
The verifier then repeats its two lookups on the returned table.
The simulation can stop on a hit. No hit stops the honest wallet. -/

namespace DeviceBinding.PSDate.DirectCache

open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal
open DateComparison (mix_cost keep_cost packetOf ps_rebuilt_stable)
open DateComparison.ByIssuer (install pair client display observed wallet_law Observation)

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

variable {L N D : ℕ} {Msg GT Nonce : Type} (C : Config L N D Msg)
    (context : PS.Public BlsG2 L → Octets)
    [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (Address GT L N D)]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})
    (cyclic : Function.Bijective (fun r : BLSScalar => r • C.pg.Y1))
    (M : Fin L → Msg) [SampleableType Nonce] (pack : Nonce → PluginNonce)
    (recipe : Config.Recipe L N) (t : C.Tape) (τ : Config.Table GT L N D)

local notation "Observation₂" => Observation GT L N D Msg Nonce
local notation "J" => C.signer e base
local notation "X" => pair C context e
local notation "A" => client C context e cyclic M pack recipe t

noncomputable def real : ProbComp Observation₂ := do
  let z ← (X).onlineStart J A
  let w := z.2.1
  let n ← $ᵗ Nonce
  display w.key n <$> (install C context w.key).rebuilt e cyclic w (pack n) recipe τ

noncomputable def model (shown : Fin D → Msg) : ProbComp Observation₂ := do
  let pk ← C.publicKeys
  let n ← $ᵗ Nonce
  display pk n <$> (install C context pk).rebuildSim e cyclic (pack n) recipe base.val τ pk shown

/-- This total public operation also handles simulated stops.
The first component keeps both queried addresses and replies. -/
noncomputable def verifyAgain (z : Observation₂) :
    ProbComp (Observation₂ × Option Bool × Config.Table GT L N D) :=
  Prod.mk z <$> DateComparison.replay ((install C context z.1).setting e) (packetOf z.2.2.2)

def Covered (prior : Finset (Address GT L N D)) : Prop :=
  ∀ pk n a v, (install C context pk).named (pack n) a v → (τ a).isSome → a ∈ prior

local notation "R" => real C context e base cyclic M pack recipe t
local notation "S" => model C context e base cyclic pack recipe

variable (adm : C.admits M)
    (lo : C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val)
    (hi : (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi)
include adm

omit [SampleableType Nonce] in
theorem issuedPrefix :
    (X).onlineStart J A = (do
      let k ← (J).keyGen
      let v ← (J).draw k
      pure (k,C.issuedHolder base M k v,(fun _ => none),[M])) :=
  C.issuedStart e base cyclic M pack 0 t adm

theorem issued :
    R τ = (do
      let k ← (J).keyGen
      let v ← (J).draw k
      let n ← $ᵗ Nonce
      let w := C.issuedHolder base M k v
      display w.key n <$> (install C context w.key).rebuilt e cyclic w (pack n) recipe τ) := by
  rw [real,issuedPrefix C context e base cyclic M pack recipe t adm]
  simp only [bind_assoc,pure_bind]

include lo hi

theorem empty :
    R (fun _ => none) =ᵈ observed C context e base cyclic M pack recipe := by
  rw [issued C context e base cyclic M pack recipe t _ adm]
  exact (wallet_law C context e base cyclic M pack recipe adm lo hi).symm

/-- On every original outcome the replay succeeds without changing
the cache. A caller can also check the exact issuer, nonce, disclosures
and recomputed digest in the packet. No table-size restriction. -/
theorem stable {z : Observation₂} (hz : z ∈ support (R τ)) :
    verifyAgain C context e z = pure (z,some true,z.2.2.2.2) ∧
    (∀ a b, τ a = some b → z.2.2.2.2 a = some b) ∧
    ∃ v, z.2.2.2.1 = some v ∧ z.2.2.1 = some v.1.2 ∧
      v.1.1.issuer = z.1 ∧ v.1.1.nonce = pack z.2.1 ∧
      v.1.1.disclosed = M ∘ C.rev ∧
      v.1.1.digest = recipe z.1 (context z.1) (pack z.2.1) v.1.1.commitments ∧
      ∀ j, ((install C context z.1).setting e).hashOf j v.1 = v.2 j := by
  rw [issued C context e base cyclic M pack recipe t τ adm] at hz
  simp only [mem_support_bind_iff,support_map] at hz
  obtain ⟨k,_,v,_,n,_,y,hy,rfl⟩ := hz
  let w := C.issuedHolder base M k v
  let B := install C context w.key
  have ok := C.issuedValid e base M lo hi k v
  obtain ⟨⟨old,check⟩,out,eq,pk,nn,raw,dg,hashes⟩ :=
    ps_rebuilt_stable B e cyclic w (pack n) recipe τ ⟨ok.issued,ok.lower,ok.upper⟩ hy
  refine ⟨?_,old,out,eq,congrArg (Option.map (fun v : Config.View GT L N D Msg => v.1.2)) eq,pk,nn,raw,?_,hashes⟩
  · have yes : (packetOf y).1.map (fun _ => true) = some true := by
      simp only [packetOf,eq,Option.map_some]
    rw [yes] at check
    unfold verifyAgain
    erw [check,map_pure]
    rfl
  · rw [dg,pk,nn]
    rfl

theorem privacy (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (prior : Finset (Address GT L N D)) (cover : Covered C context pack τ prior) :
    Session.tv (R τ) (S τ (M ∘ C.rev)) ≤ (prior.card : ℝ≥0∞) / blsOrder := by
  let : MeasurableSpace Observation₂ := ⊤
  let sim := fun pk : PS.Public BlsG2 L => do
    let n ← $ᵗ Nonce
    display pk n <$> (install C context pk).rebuildSim e cyclic (pack n) recipe
      base.val τ pk (M ∘ C.rev)
  have law := EvalDistEq.bind_right (J).keyGen fun k =>
    EvalDistEq.bind_const ((J).draw k) (sim (PS.publicKey C.base k))
  rw [issued C context e base cyclic M pack recipe t τ adm,
    model,Config.publicKeys,bind_map_left,Session.tv]
  erw [measureETVDist_congr EvalDistEq.rfl law.symm]
  refine mix_cost _ _ _ _ fun k => ?_
  refine mix_cost _ _ _ _ fun v => ?_
  refine mix_cost _ _ _ _ fun n => ?_
  let w := C.issuedHolder base M k v
  let B := install C context w.key
  have ok := C.issuedValid e base M lo hi k v
  exact (keep_cost _ _ (display w.key n)).trans (B.rebuilt_privacy e cyclic w
    (pack n) recipe base.val τ gen ⟨ok.issued,ok.lower,ok.upper⟩ prior (cover w.key n))

theorem replayPrivacy (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (prior : Finset (Address GT L N D)) (cover : Covered C context pack τ prior) :
    Session.tv (R τ >>= verifyAgain C context e)
      (S τ (M ∘ C.rev) >>= verifyAgain C context e) ≤ (prior.card : ℝ≥0∞) / blsOrder :=
  (Session.postprocess _ _ _).trans
    (privacy C context e base cyclic M pack recipe t τ adm lo hi gen prior cover)

end DeviceBinding.PSDate.DirectCache
