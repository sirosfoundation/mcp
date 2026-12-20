-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AuxiliaryRegisteredReplay

namespace DeviceBinding.SharedShaReplay.AuxiliaryCommon
open OracleComp OracleSpec SharedShaXmd ShakeFork Rewinding Socket CanonicalFourSlot

variable {G1 Tom Out : Type} {limbs coreCount L : Nat} {profile : Profile} {cfg : TransferConfig}
variable [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
variable {I : Issuer BLSScalar G1 L} (pg : PedGens G1)
variable (v : PreNonceVerifier G1 Tom Out limbs coreCount L cfg I pg)
local notation "Obs" => InnerDigestNative.Observation Out limbs cfg.reps

/-- Missing a required auxiliary partner on a scoring registered pass.
Both the original and the replacement SHAKE words are sampled as in
the physical two-pass experiment. q is the wallet's SHA charge. -/
theorem registered_search_loss {R : Type} [Fintype R] (rounds : R → SMRound) (indexFits : limbs * cfg.reps ≤ 65536)
    (GT HT : Tom) (valid : cfg.Valid) (k : I.K) (schemaWidth : Nat) (nonce : ByteArray)
    (outside : ByteArray → BindingDigest) (secret : P256Scalar) (outsideShake : ByteArray → Prefix128)
    (P : OracleComp Client Out) (parsed : ParsedBindingTail pg v) (log : SigningLog)
    (q : Nat) (walletBudget : PFunctor.FreeM.IsChargeBound P clientShaCharge q) (ht hx T U : Nat) :
    let score := registeredScore (profile := profile) pg v GT HT valid k schemaWidth nonce
    let scored := fun r : PhysicalReport Obs Obs => score r.1.1
    let root := fun r : PhysicalReport Obs Obs => r.1.1.1.binding
    let fits := valid.challengeMax.trans (by decide : 128 ≤ 256)
    let cost := q + registeredVerifierShaCharge profile limbs cfg.reps
    let run := registeredSearch (profile := profile) pg v outside secret outsideShake parsed P log T U
    Pr{let z ← run}[scored (z.2.1.1 z.2.1.2) = true ∧
      searchMiss fits outside rounds z.2.1.1 scored root z.2.1.2 z.2.2] ≤
      scarcityAllowance limbs cfg.reps cfg.bc (cost+cost) (Fintype.card R) ht hx +
        trialAllowance limbs cfg.reps (Fintype.card R) ht hx T U := by
  intro score scored root fits cost run
  let pass := observePublicPass (profile := profile) pg v parsed P
  have spent : PFunctor.FreeM.IsChargeBound pass clientShaCharge cost :=
    walletBudget.bind fun o => registeredObserve_sha_charge (profile := profile) pg v parsed o
  dsimp only [run, registeredSearch]
  apply prEvent_bind_le_of_forall_le
  intro x
  have bound := signed_search_loss rounds fits indexFits outside secret (joinedShake outsideShake x.1) pass
    (registeredChoice outsideShake x pass) log cost cost spent (fun _ => spent)
    score (fun a : Obs × SigningLog => a.1.binding) ht hx T U
  have attach {C : Type} (r : ProbComp C) : (do let z ← r; pure (x,z)) = Prod.mk x <$> r := (map_eq_bind_pure_comp ..).symm
  rw [attach, prEvent_map]
  exact bound

end DeviceBinding.SharedShaReplay.AuxiliaryCommon
