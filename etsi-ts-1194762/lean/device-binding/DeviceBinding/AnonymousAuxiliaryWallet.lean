-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousReplayWordPoolLaw
import DeviceBinding.AnonymousDigestWalletTape
import DeviceBinding.AnonymousMatchedSignerWorld

/-! A bounded native wallet schedule for the registered SHA replay sites.
The choice of an XMD first block uses an ordinary public SHA read. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd
open Rewinding

inductive AuxiliaryJob (limbs : Nat) where
  | transfer (j : Fin limbs) (trial : Nat)
  | field (r : Option SMRound) (trial : Nat)
  | bbs (trial : Nat)
deriving DecidableEq

def fieldRounds : Profile → List (Option SMRound)
  | .sharedBit => [none]
  | .separatePA => none :: (List.finRange 128).map some

def auxiliaryJobs (p : Profile) (limbs T U V : Nat) : List (AuxiliaryJob limbs) :=
  (List.finRange limbs).flatMap (fun j => (List.range T).map (.transfer j)) ++
    (fieldRounds p).flatMap (fun r => (List.range U).map (.field r)) ++ (List.range V).map .bbs

theorem auxiliaryJobs_length (p : Profile) (limbs T U V : Nat) :
    (auxiliaryJobs p limbs T U V).length =
      limbs*T + (match p with | .sharedBit => 1 | .separatePA => 129)*U + V := by
  cases p <;> simp [auxiliaryJobs,fieldRounds,List.length_flatMap, List.sum_replicate, Nat.mul_comm,Function.comp_def] <;> omega

/-- Every selection is determined by already public data. A field/BBS job reads
the original B0 before selecting its first block. The ordinary signer and public
reader subsequently use the very same byte routing in walletPass. -/
def jobRoute {limbs honest : Nat} (reps : Nat) (root : BindingDigest) (payload : ByteArray) :
    AuxiliaryJob limbs → OracleComp (Requests honest) (ByteArray → ByteArray)
  | .transfer j trial => pure (transferPoolRoute (reps := reps) trial root j)
  | .field r trial => do
    let seed ← (Requests honest).query (.inr (replayAddress 0 (b0Key (roleInput r root) (roleDST r))))
    pure (scalarPoolRoute 1 trial (blockKey seed.val 1 (roleDST r)))
  | .bbs trial => do
    let seed ← (Requests honest).query (.inr (replayAddress 0 (b0Key payload bbsTag)))
    pure (scalarPoolRoute 2 trial (blockKey seed.val 1 bbsTag))

noncomputable def runJobs {honest limbs : Nat} {A : Type} (reps : Nat) (root : BindingDigest)
    (payload : ByteArray) (P : OracleComp (WalletClient honest) A) :
    List (AuxiliaryJob limbs) → fixedTape.World → LocalShakeCache → OracleComp (Requests honest)
      (List (AuxiliaryJob limbs × A × WalletLog honest) × fixedTape.World × LocalShakeCache)
  | [], tape, shake => pure ([],tape,shake)
  | j :: jobs, tape, shake => do
    let route ← jobRoute reps root payload j
    let ((a,log),tape',shake') ← walletPass route P tape shake
    let (others,tape'',shake'') ← runJobs reps root payload P jobs tape' shake'
    pure ((j,a,log) :: others,tape'',shake'')

/-- All returned wallet observations and pass logs carry their originating
job. The traversal makes exactly one pass for each listed job. -/
theorem runJobs_tags {honest limbs : Nat} {A : Type} (reps : Nat) (root : BindingDigest)
    (payload : ByteArray) (P : OracleComp (WalletClient honest) A)
    (jobs : List (AuxiliaryJob limbs)) (tape : fixedTape.World) (shake : LocalShakeCache) :
    ∀ z ∈ support (runJobs reps root payload P jobs tape shake), z.1.map Prod.fst = jobs := by
  induction jobs generalizing tape shake with
  | nil => simp [runJobs]
  | cons j jobs ih =>
    intro z hz
    simp only [runJobs, support_bind, Set.mem_iUnion, exists_prop, support_pure, Set.mem_singleton_iff] at hz
    rcases hz with ⟨_,_,⟨⟨a,l⟩,t,c⟩,_,⟨ys,ts,cs⟩,hy,rfl⟩
    change j :: ys.map Prod.fst = j :: jobs
    exact congrArg (List.cons j) (ih t c (ys,ts,cs) hy)
end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
