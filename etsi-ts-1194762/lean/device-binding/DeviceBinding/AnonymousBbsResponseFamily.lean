-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousBbsSignedSearch
import DeviceBinding.AnonymousDigestSigningResolved

/-! # One indexed signing response environment on every BBS search line -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.ShakeFork SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd

variable {honest : Nat} {A : Type}

open MultiUser.DigestSigning (Key Reply signed signedPass)

def tableReplies (tab : Key honest → Reply) : DigestReplies honest := fun i key msg digest =>
  tab (i,key,msg,digest)

private theorem runAt_route (outside : ByteArray → BindingDigest) (t : SeedTable) (key : ByteArray) :
    runAt (routeFirst outside bbsTag key) t = joinFirst outside bbsTag t key := by
  unfold routeFirst joinFirst
  split <;> rfl

private theorem runAt_bind {B C : Type} (p : OracleComp SeedOracle B) (k : B → OracleComp SeedOracle C) (t : SeedTable) :
    runAt (p >>= k) t = runAt (k (runAt p t)) t := by
  unfold runAt
  rw [simulateQ_bind]
  rfl

/-- At every BBS table, the search sees the same return as the actual
addressed signer after its private response table and wallet tape are fixed. -/
theorem signedSeedProgram_exact (outside : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) (t : SeedTable) :
    runAt (signedSeedProgram outside (tableReplies tab) P tape st.1) t =
      ((simulateQ (r := StateM TapeState) deterministicTape
        ((simulateQ (signed (joinFirst outside bbsTag t) tab) P).run st)).run tape).1.1 := by
  induction P using OracleComp.inductionOn generalizing tape st with
  | pure a => rfl
  | query_bind q next ih =>
    rcases q with (n | ⟨key,msg⟩) | msg
    · change runAt (signedSeedProgram outside _ (next (deterministicTape n tape).1)
        (deterministicTape n tape).2 st.1) t = _
      simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, signed, StateT.run_lift, bind_assoc,
        pure_bind]
      exact ih _ _ st
    · change runAt (routeFirst outside bbsTag msg >>= fun h =>
        signedSeedProgram outside _ (next (tableReplies tab st.1 key msg h)) tape (st.1+1)) t = _
      rw [runAt_bind,runAt_route]
      simp only [simulateQ_bind, simulateQ_spec_query, signed, StateT.run]
      exact ih _ tape (Signing.advanceLog st (key,msg) _)
    · change runAt (routeFirst outside bbsTag msg >>= fun h =>
        signedSeedProgram outside _ (next h) tape st.1) t = _
      rw [runAt_bind,runAt_route]
      simp only [simulateQ_bind, simulateQ_spec_query, signed, StateT.run]
      exact ih _ tape st

/-- All BBS tables use one wallet tape on every supported eager response
family. The response table is indexed by ordinal, handle, bytes and digest. -/
theorem signedSeedFamily_realized (outside : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (P : OracleComp (MultiUser.Ports honest) A) (F : SeedTable → A × MultiUser.DigestSigning.WalletLog honest)
    (supported : F ∈ support (fixedTape.eagerTable (fun t =>
      signedPass (joinFirst outside bbsTag t) tab P))) :
    ∃ tape : TapeState, ∀ t, runAt (signedSeedProgram outside (tableReplies tab) P tape 0) t = (F t).1 := by
  obtain ⟨world,law⟩ := eagerTable_fixedEnvironment _ F supported
  refine ⟨(world,fixedTape.begin),fun t => ?_⟩
  have obs := congrArg Prod.fst (law t)
  simp only [signedPass, simulateQ_map, StateT.run_map] at obs
  exact (signedSeedProgram_exact outside tab P _ (0,[]) t).trans obs

end DeviceBinding.AnonymousEnrollment.Search
