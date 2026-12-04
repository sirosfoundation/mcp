-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryTransferRaw
import DeviceBinding.ShakeForkSettledTape
import DeviceBinding.SharedShaAuthenticationBudget

/-! Availability of per-limb auxiliary partners for a probabilistic signed
client. Use one supported private response table for every modified public
SHA table. Device signatures are computed on the digest returned by that
table, with the original signing log retained in each scored output. -/
namespace DeviceBinding.SharedShaReplay.AuxiliaryTransfer
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding ShakeFork.Counting

def onTape {A : Type} (P : OracleComp Raw A) (state : TapeState) : OracleComp RawSHA A :=
  OracleComp.recOn (motive := fun _ => TapeState → OracleComp RawSHA A) P
    (fun a _ => pure a)
    (fun t _ k s => match t with
      | .inl n => let z := deterministicTape n s; k z.1 z.2
      | .inr key => RawSHA.query key >>= fun d => k d s) state

theorem onTape_exact {A : Type} (P : OracleComp Raw A) (sha : ByteArray → BindingDigest) (s : TapeState) :
    run (onTape P s) sha =
      ((simulateQ (r := StateM TapeState) deterministicTape (simulateQ (Signing.Table.fixed sha) P)).run s).1 := by
  induction P using OracleComp.inductionOn generalizing s with
  | pure a => rfl
  | query_bind t next ih =>
    cases t with
    | inl n =>
      change run (onTape (next (deterministicTape n s).1) (deterministicTape n s).2) sha = _
      simp only [simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed, StateT.run_bind]
      exact ih (deterministicTape n s).1 (deterministicTape n s).2
    | inr key =>
      change run (((RawSHA.query key : OracleComp RawSHA _) >>= fun d => onTape (next d) s)) sha = _
      simp only [run, simulateQ_bind, simulateQ_spec_query, Signing.Table.fixed, pure_bind]
      exact ih (sha key) s

theorem onTape_budget {A : Type} (P : OracleComp Raw A) (s : TapeState) (q : Nat)
    (budget : IsQueryBoundP P rawShaQuery q) : IsQueryBoundP (onTape P s) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing q s with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind t next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    cases t with
    | inl n =>
      exact ih (deterministicTape n s).1 (deterministicTape n s).2 q (budget.2 _)
    | inr key =>
      change IsQueryBoundP ((RawSHA.query key : OracleComp RawSHA _) >>= fun d => onTape (next d) s) _ q
      rw [isQueryBoundP_query_bind_iff]
      exact ⟨Or.inr (budget.1.resolve_left (by simp [rawShaQuery])), fun w => ih _ s _ (budget.2 w)⟩

noncomputable def outputs {limbs reps : Nat} {A : Type} (outside : ByteArray → BindingDigest)
    (P : OracleComp Raw A) : ProbComp (Blocks limbs reps → A) :=
  fixedTape.eagerTable (fun b => simulateQ (Signing.Table.fixed (joined outside b)) P)

/-- Every supported response table of the actual randomized raw program
obeys the same finite rare-original bound, including adaptive public queries.
The secret-key signing handler may re-evaluate the exact input on a modified
table within this auxiliary experiment. -/
theorem signed_few_partners {limbs reps bits q : Nat} (fits : bits ≤ 256)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    {A : Type} (P : OracleComp Client A) (log : SigningLog)
    (score : A × SigningLog → Bool) (site : A × SigningLog → Site limbs) (h : Nat)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q)
    (F : Blocks limbs reps → A × SigningLog)
    (supported : F ∈ support (outputs outside (lowerRaw (compileMarked secret shake P log)))) :
    let acc := Finset.univ.filter fun b => score (F b) = true
    let pick := fun b => site (F b)
    let different := fun (c : Blocks limbs reps) w => limbChallenge bits fits w ≠ limbChallenge bits fits (c (pick c))
    let rare := acc.filter fun c => (usable acc pick different c).card ≤ h
    Fintype.card (TransferBlock reps) * rare.card ≤
      Fintype.card (Blocks limbs reps) * (q+1) * ((2 ^ (256-bits)) ^ reps + h) := by
  let program := lowerRaw (compileMarked secret shake P log)
  obtain ⟨tape, law⟩ := eagerTable_fixedEnvironment
    (fun b : Blocks limbs reps => simulateQ (Signing.Table.fixed (joined outside b)) program) F supported
  let st : TapeState := (tape, fixedTape.begin)
  have same : (fun b : Blocks limbs reps => run (onTape program st) (joined outside b)) = F := by
    funext b
    exact (onTape_exact program _ st).trans (law b)
  have bound := raw_few_partners (reps := reps) fits outside (onTape program st) score site h
    (onTape_budget program st q (compileRaw_sha_budget secret shake P log q budget))
  dsimp only at bound ⊢
  simpa only [congrFun same] using bound

open Socket CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- All signed limbs on one accepted original admit their own partners
except on the union of the per-limb rare sets. The wallet, registered byte
observer and randomized signer share a SHA table. Each candidate transfer
partner must produce another accepted response at the original digest. -/
theorem registered_any_limb_rare (GT HT : Tom) (valid : cfg.Valid) (k : I.K)
    (schemaWidth : Nat) (nonce : ByteArray) (parsed : ParsedBindingTail pg v)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (shake : ByteArray → Prefix128)
    (P : OracleComp Client Out) (log : SigningLog) (h q : Nat)
    (budget : PFunctor.FreeM.IsChargeBound P clientShaCharge q)
    (F : Blocks limbs cfg.reps → Obs × SigningLog)
    (supported : F ∈ support (outputs outside (lowerRaw (compileMarked secret shake
      (observePublicPass (profile := profile) pg v parsed P) log)))) :
    let fits : cfg.bc ≤ 256 := valid.challengeMax.trans (by decide)
    let acc := Finset.univ.filter fun b => registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce (F b) = true
    let pick := fun (j : Fin limbs) b => ((F b).1.binding, j)
    let rare := fun j => acc.filter fun c => (usable acc (pick j)
      (fun orig w => limbChallenge cfg.bc fits w ≠ limbChallenge cfg.bc fits (orig (pick j orig))) c).card ≤ h
    let cost := q + registeredVerifierShaCharge profile limbs cfg.reps + 1
    Fintype.card (TransferBlock cfg.reps) * (Finset.univ.biUnion rare).card ≤
      limbs * (Fintype.card (Blocks limbs cfg.reps) * cost * ((2^(256-cfg.bc))^cfg.reps + h)) := by
  intro fits acc pick rare cost
  let pass := observePublicPass (profile := profile) pg v parsed P
  have withinBudget : PFunctor.FreeM.IsChargeBound pass clientShaCharge (q + registeredVerifierShaCharge profile limbs cfg.reps) :=
    budget.bind fun o => registeredObserve_sha_charge (profile := profile) pg v parsed o
  have single (j : Fin limbs) := signed_few_partners fits outside secret shake pass log
    (registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce)
    (fun z => (z.1.binding,j)) h withinBudget F supported
  calc
    _ ≤ Fintype.card (TransferBlock cfg.reps) * (∑ j, (rare j).card) :=
      Nat.mul_le_mul_left _ (Finset.card_biUnion_le)
    _ = ∑ j, Fintype.card (TransferBlock cfg.reps) * (rare j).card := Finset.mul_sum ..
    _ ≤ _ := (Finset.sum_le_sum (fun j _ => single j)).trans_eq (by simp [cost])

end DeviceBinding.SharedShaReplay.AuxiliaryTransfer
