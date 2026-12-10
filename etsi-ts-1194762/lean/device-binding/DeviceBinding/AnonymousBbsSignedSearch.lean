-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchBounds
import DeviceBinding.AnonymousMultiUserSigning

/-! # The BBS search with an arbitrary indexed device signing history

Fix the wallet coin tape and the response environment for the analysis.
A response is indexed by call number, key, exact message and the SHA value
read in this trial. Thus a repeated call under a changed digest cannot use a
response for the old digest. Every logical signing call costs a SHA read.
-/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.ShakeFork
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.AuxiliaryTransfer

variable {honest : Nat} {A : Type}

/-- Response table used in the analysis after the signing environment is fixed. -/
abbrev DigestReplies (honest : Nat) := Nat → Fin honest → ByteArray → BindingDigest →
    Option (Signing.Signature P256Scalar)

def signedSeedCost (u : (MultiUser.Ports honest).Domain) : Bool :=
  match u with
  | .inl (.inl _) => false
  | _ => true

/-- Only under this interpretation of signatures may the prover be placed
on a line of BBS first-block values for the scarcity argument. -/
def signedSeedProgram (outside : ByteArray → BindingDigest) (reply : DigestReplies honest)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState) (ordinal : Nat) :
    OracleComp SeedOracle A :=
  OracleComp.recOn (motive := fun _ => TapeState → Nat → OracleComp SeedOracle A) P
    (fun a _ _ => pure a)
    (fun u _ next st i => match u with
      | .inl (.inl n) => let z := deterministicTape n st; next z.1 z.2 i
      | .inl (.inr (key,msg)) => routeFirst outside bbsTag msg >>= fun h => next (reply i key msg h) st (i+1)
      | .inr msg => routeFirst outside bbsTag msg >>= fun h => next h st i) tape ordinal

private theorem routeOne (outside : ByteArray → BindingDigest) (msg : ByteArray) :
    IsQueryBoundP (routeFirst outside bbsTag msg) (fun _ => True) 1 := by
  unfold routeFirst
  split
  · exact isQueryBoundP_pure _ _ _
  · exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)

theorem signedSeedProgram_budget (outside : ByteArray → BindingDigest) (reply : DigestReplies honest)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState) (ordinal q : Nat)
    (budget : IsQueryBoundP P (fun t => signedSeedCost t = true) q) :
    IsQueryBoundP (signedSeedProgram outside reply P tape ordinal) (fun _ => True) q := by
  induction P using OracleComp.inductionOn generalizing tape ordinal q with
  | pure a => exact isQueryBoundP_pure _ _ _
  | query_bind u next ih =>
    rw [isQueryBoundP_query_bind_iff] at budget
    rcases u with (n | ⟨key,msg⟩) | msg
    · exact ih _ _ _ _ (by simpa only [show signedSeedCost (honest := honest) (.inl (.inl n)) = false from rfl, Bool.false_eq_true, ite_false, Nat.sub_zero] using budget.2 _)
    · have hq : 0 < q := budget.1.resolve_left (by simp [signedSeedCost])
      change IsQueryBoundP (routeFirst outside bbsTag msg >>= _) _ q
      rw [show q = 1 + (q-1) by omega]
      exact isQueryBoundP_bind (routeOne outside msg) (fun h _ => ih _ _ _ _
        (by simpa only [show signedSeedCost (.inl (.inr (key,msg))) = true from rfl, ite_true] using budget.2 _))
    · have hq : 0 < q := budget.1.resolve_left (by simp [signedSeedCost])
      change IsQueryBoundP (routeFirst outside bbsTag msg >>= _) _ q
      rw [show q = 1 + (q-1) by omega]
      exact isQueryBoundP_bind (routeOne outside msg) (fun h _ => ih _ _ _ _
        (by simpa only [show signedSeedCost (honest := honest) (.inr msg) = true from rfl, ite_true] using budget.2 _))

/-- The budget covers both public reads and every indexed signing query. The
condition on the original seed is the actual pre-nonce free-cell condition. -/
theorem signedSeedSearch_miss (prior : BindingDigest → Option BindingDigest)
    (outside : ByteArray → BindingDigest) (reply : DigestReplies honest)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState) (ordinal : Nat)
    (score : A → Bool) (payload : A → ByteArray) (q h trials : Nat)
    (budget : IsQueryBoundP P (fun t => signedSeedCost t = true) q) :
    let program := signedSeedProgram outside reply P tape ordinal
    let seed := fun a => outside (b0Key (payload a) bbsTag)
    let eligible := fun a => score a && (prior (seed a)).isNone
    let prog := withPrefix prior program
    Pr{let z ← attempt prog eligible seed (bbsProject outside) trials}[
      eligible (runAt prog z.1) = true ∧ z.2 = none] ≤ bbsAllowance q h trials := by
  exact bbs_miss prior outside _ score payload q h trials
    (signedSeedProgram_budget outside reply P tape ordinal q budget)

end DeviceBinding.AnonymousEnrollment.Search
