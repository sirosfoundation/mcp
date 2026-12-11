-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousAllReplayPasses

/-! A finite index for the adaptive registered replay family. BBS payloads
may have arbitrary byte length. The only parameter its XMD fork needs from
the original is its logged first seed. -/
namespace DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
open OracleComp OracleSpec SharedShaXmd SharedShaReplay
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd

abbrev PhaseIndex (limbs S T U V : Nat) := Unit ⊕
  (BindingDigest × Fin S) ⊕ (BindingDigest × Fin limbs × Fin T) ⊕
  (BindingDigest × Option SMRound × Fin U) ⊕ (BindingDigest × Fin V)

def phase {limbs S T U V : Nat} (words : Fin S → Prefix128) : PhaseIndex limbs S T U V → ReplayPass limbs
  | .inl _ => .original
  | .inr (.inl (root,i)) => .shake (ShakeProjection.address root) (words i)
  | .inr (.inr (.inl (root,j,i))) => .auxiliary root ByteArray.empty (.transfer j i.val)
  | .inr (.inr (.inr (.inl (root,r,i)))) => .auxiliary root ByteArray.empty (.field r i.val)
  | .inr (.inr (.inr (.inr (seed,i)))) => .bbsSeed seed i.val

structure Center where
  binding : BindingDigest
  bbsSeed : BindingDigest

/-- This final ordinary SHA read is part of reading the retained presentation.
Including it makes the set of possible *fork indices* finite even for an
unbounded raw wire and non-serializable wallet state. -/
def readCenter {honest : Nat} (root : BindingDigest) (payload : ByteArray) :
    OracleComp (WalletClient honest) Center := do
  let seed ← (WalletClient honest).query (.inr (.inl (.inl (b0Key payload bbsTag))))
  pure ⟨root,seed⟩

theorem centerBbsRoute {limbs : Nat} (H : ByteArray → BindingDigest) (reps trial : Nat) (root : BindingDigest)
    (payload : ByteArray) : ReplayPass.fixed (limbs := limbs) H reps
      (.bbsSeed (H (replayAddress 0 (b0Key payload bbsTag))) trial) =
    ReplayPass.fixed (limbs := limbs) H reps (.auxiliary root payload (.bbs trial)) := rfl

/-- The order and caps are public. Every later choice is formed from the
oldest (original) row. Later observations can never redirect the next fork. -/
def choices {limbs : Nat} (p : Profile) (S T U V : Nat) (c : Center) :
    List (PhaseIndex limbs S T U V) :=
  (List.finRange S).map (fun i => .inr (.inl (c.binding,i))) ++
  (List.finRange limbs).flatMap (fun j => (List.finRange T).map (fun i => .inr (.inr (.inl (c.binding,j,i)))) ) ++
  (fieldRounds p).flatMap (fun r => (List.finRange U).map (fun i => .inr (.inr (.inr (.inl (c.binding,r,i)))))) ++
  (List.finRange V).map (fun i => .inr (.inr (.inr (.inr (c.bbsSeed,i)))))

theorem choices_length (p : Profile) (limbs S T U V : Nat) (c : Center) :
    (choices (limbs := limbs) p S T U V c).length =
      S + limbs*T + (match p with | .sharedBit => 1 | .separatePA => 129)*U + V := by
  cases p <;> simp [choices,fieldRounds,List.length_flatMap,List.sum_replicate,Nat.mul_comm,Function.comp_def] <;> omega

def selectOriginal {A : Type} {limbs : Nat} (center : A → Option Center) (p : Profile) (S T U V : Nat) :
    Nat → List A → PhaseIndex limbs S T U V
  | 0,_ => .inl ()
  | i+1,rows => ((rows.getLast? >>= center).bind fun c => (choices p S T U V c)[i]?).getD (.inl ())

theorem selectOriginal_same {A : Type} {limbs : Nat} (center : A → Option Center) (p : Profile)
    (S T U V i : Nat) (original : A) (newer : List A) :
    selectOriginal (limbs := limbs) center p S T U V (i+1) (newer ++ [original]) =
      ((center original).bind fun c => (choices p S T U V c)[i]?).getD (.inl ()) := by
  simp [selectOriginal]

end DeviceBinding.AnonymousEnrollment.MultiUser.DigestSigning
