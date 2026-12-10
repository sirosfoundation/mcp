-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.AnonymousSearchAuxiliary
import DeviceBinding.AnonymousBbsResponseFamily

/-! One response environment and wallet tape across every joint SHA replay. -/
namespace DeviceBinding.AnonymousEnrollment.Search
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Rewinding
open SharedShaReplay.AuxiliaryCommon SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork
open MultiUser.DigestSigning (Key Reply signed signedPass)
variable {honest : Nat} {A X : Type}

theorem signedRaw_exact (sha : ByteArray → BindingDigest) (tab : Key honest → Reply)
    (P : OracleComp (MultiUser.Ports honest) A) (tape : TapeState)
    (st : Signing.PassLog P256Scalar (SignRequest honest)) :
    AuxiliaryTransfer.run (signedRaw (tableReplies tab) P tape st.1) sha =
      ((simulateQ (r := StateM TapeState) deterministicTape
        ((simulateQ (signed sha tab) P).run st)).run tape).1.1 := by
  induction P using OracleComp.inductionOn generalizing tape st with
  | pure _ => rfl
  | query_bind q next ih =>
    rcases q with (n | ⟨key,msg⟩) | msg
    · change AuxiliaryTransfer.run (signedRaw _ (next (deterministicTape n tape).1)
        (deterministicTape n tape).2 st.1) sha = _
      simp only [simulateQ_bind,simulateQ_spec_query,StateT.run_bind,signed,StateT.run_lift,bind_assoc,pure_bind]
      exact ih _ _ st
    · change AuxiliaryTransfer.run ((AuxiliaryTransfer.RawSHA.query msg : OracleComp AuxiliaryTransfer.RawSHA BindingDigest) >>= fun h =>
        signedRaw _ (next (tableReplies tab st.1 key msg h)) tape (st.1+1)) sha = _
      simp only [AuxiliaryTransfer.run, simulateQ_bind, simulateQ_spec_query, signed, StateT.run]
      exact ih _ tape (Signing.advanceLog st (key,msg) _)
    · change AuxiliaryTransfer.run ((AuxiliaryTransfer.RawSHA.query msg : OracleComp AuxiliaryTransfer.RawSHA BindingDigest) >>= fun h =>
        signedRaw _ (next h) tape st.1) sha = _
      simp only [AuxiliaryTransfer.run, simulateQ_bind, simulateQ_spec_query, signed, StateT.run]
      exact ih _ tape st

/-- An arbitrary family of virtual SHA tables shares one original private tape.
This permits simultaneous scoring of transfer, link, PA and BBS alternatives,
including SHA reads made by device-signing requests on any of those runs. -/
theorem signedRawFamily_realized [Finite X] (tables : X → ByteArray → BindingDigest) (tab : Key honest → Reply)
    (P : OracleComp (MultiUser.Ports honest) A) (F : X → A × MultiUser.DigestSigning.WalletLog honest)
    (supported : F ∈ support (fixedTape.eagerTable (fun x => signedPass (tables x) tab P))) :
    ∃ tape : TapeState, ∀ x, AuxiliaryTransfer.run (signedRaw (tableReplies tab) P tape 0) (tables x) =
      (F x).1 := by
  obtain ⟨world,law⟩ := eagerTable_fixedEnvironment _ F supported
  refine ⟨(world,fixedTape.begin),fun x => ?_⟩
  have obs := congrArg Prod.fst (law x)
  simp only [signedPass, simulateQ_map, StateT.run_map] at obs
  exact (signedRaw_exact (tables x) tab P _ (0,[]) ).trans obs

end DeviceBinding.AnonymousEnrollment.Search
