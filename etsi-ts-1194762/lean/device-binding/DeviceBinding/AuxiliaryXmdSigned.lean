-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryXmdRouting
import DeviceBinding.AuxiliaryXmdAnchor
import DeviceBinding.AuxiliaryTransferSigned

/-! Quantify the scarcity of link and point-addition partners in the signed
registered pass. Replays use the same private tape and role-specific outside
table. The PA family shares one outside table across all 128 rounds. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryXmd
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding ShakeFork.Counting Socket CanonicalFourSlot

noncomputable def outputs {A : Type} (outside : ByteArray → BindingDigest) (dst : ByteArray) (P : OracleComp Raw A) :
    ProbComp (SeedTable → A) :=
  fixedTape.eagerTable (fun b => simulateQ (Signing.Table.fixed (joinFirst outside dst b)) P)

/-- The bad mass is over original first-block tables. At each counted
original at most h alternate first-block answers score, keep the same seed,
and change the field challenge. -/
noncomputable def rareTables {A : Type} (outside : ByteArray → BindingDigest) (dst : ByteArray)
    (F : SeedTable → A) (score : A → Bool) (msg : A → ByteArray) (h : Nat) : Finset SeedTable :=
  let acc := Finset.univ.filter fun b => score (F b) = true
  let pick := fun b => outside (b0Key (msg (F b)) dst)
  let field := fun b (w : BindingDigest) =>
    fieldChallenge (toFieldWord (output w (outside (blockKey ((pick b).val ^^^ w.val) 2 dst))))
  acc.filter fun c => (usable acc pick (fun x w => field x w ≠ field x (x (pick x))) c).card ≤ h

/-- Exact semantic readback for the compatibility filter. When lookup returns
to the selected seed, the projected inequality compares the fields actually
computed on the two tables at their independently selected messages. -/
theorem changed_iff_observed (outside : ByteArray → BindingDigest) (dst : ByteArray)
    (b : SeedTable) (w : BindingDigest) (original replay : ByteArray)
    (same : outside (b0Key replay dst) = outside (b0Key original dst)) :
    let seed := outside (b0Key original dst)
    let project := fun v : BindingDigest => fieldChallenge (toFieldWord
      (output v (outside (blockKey (seed.val ^^^ v.val) 2 dst))))
    project w ≠ project (b seed) ↔
      fieldChallenge (toFieldWord (fixedExpand (joinFirst outside dst (Function.update b seed w)) replay dst)) ≠
      fieldChallenge (toFieldWord (fixedExpand (joinFirst outside dst b) original dst)) := by
  dsimp only
  rw [joined_expand outside replay, joined_expand outside original]
  simp only [same, Function.update_self]

theorem signed_few_partners {A : Type} (outside : ByteArray → BindingDigest) (dst : ByteArray)
    (secret : P256Scalar) (shake : ByteArray → Prefix128) (P : OracleComp Client A) (log : SigningLog)
    (score : A × SigningLog → Bool) (msg : A × SigningLog → ByteArray) (q h : Nat)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) (F : SeedTable → A × SigningLog)
    (supported : F ∈ support (outputs outside dst (lowerRaw (compileMarked secret shake P log)))) :
    Fintype.card BindingDigest * (rareTables outside dst F score msg h).card ≤
      Fintype.card SeedTable * (q+1) * (fieldFiberBound+h) := by
  let program := lowerRaw (compileMarked secret shake P log)
  obtain ⟨tape, law⟩ := eagerTable_fixedEnvironment
    (fun b : SeedTable => simulateQ (Signing.Table.fixed (joinFirst outside dst b)) program) F supported
  let st : TapeState := (tape, fixedTape.begin)
  have same : (fun b : SeedTable => AuxiliaryTransfer.run (AuxiliaryTransfer.onTape program st) (joinFirst outside dst b)) = F := by
    funext b
    exact (AuxiliaryTransfer.onTape_exact program _ st).trans (law b)
  have bound := raw_few_partners (AuxiliaryTransfer.onTape program st) outside dst score msg q h
    (AuxiliaryTransfer.onTape_budget program st q (compileRaw_sha_budget secret shake P log q budget))
  unfold rareTables
  dsimp only at bound ⊢
  simpa only [congrFun same] using bound

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- For the link take the singleton role family at its registered tag.
For separate PA take all round numbers at the registered PA tag. All
members of one family are counted against the same original signed pass. -/
theorem registered_role_family {R : Type} [Fintype R] (roles : R → Option SMRound) (dst : ByteArray)
    (actual : ∀ i, roleDST (roles i) = dst) (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (parsed : ParsedBindingTail pg v)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) (log : SigningLog) (h q : Nat)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q)
    (F : SeedTable → Obs × SigningLog)
    (supported : F ∈ support (outputs outside dst (lowerRaw (compileMarked secret shake
      (observePublicPass (profile := profile) pg v parsed P) log)))) :
    let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let rare := fun i => rareTables outside (roleDST (roles i)) F score (fun z => roleInput (roles i) z.1.binding) h
    Fintype.card BindingDigest * (Finset.univ.biUnion rare).card ≤
      Fintype.card R * (Fintype.card SeedTable * (q + registeredVerifierShaCharge profile limbs cfg.reps + 1) *
        (fieldFiberBound+h)) := by
  intro score rare
  let pass := observePublicPass (profile := profile) pg v parsed P
  have withinBudget : PFunctor.FreeM.IsChargeBound pass clientShaCharge (q + registeredVerifierShaCharge profile limbs cfg.reps) :=
    budget.bind fun o => registeredObserve_sha_charge (profile := profile) pg v parsed o
  have single (i : R) : Fintype.card BindingDigest * (rare i).card ≤
      Fintype.card SeedTable * (q + registeredVerifierShaCharge profile limbs cfg.reps + 1) * (fieldFiberBound+h) := by
    dsimp only [rare]
    rw [actual i]
    exact signed_few_partners outside dst secret shake pass log score
      (fun z => roleInput (roles i) z.1.binding) _ h withinBudget F supported
  calc
    _ ≤ Fintype.card BindingDigest * (∑ i, (rare i).card) := Nat.mul_le_mul_left _ Finset.card_biUnion_le
    _ = ∑ i, Fintype.card BindingDigest * (rare i).card := Finset.mul_sum ..
    _ ≤ _ := (Finset.sum_le_sum (fun i _ => single i)).trans_eq (by simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul])

end DeviceBinding.SharedShaReplay.AuxiliaryXmd
