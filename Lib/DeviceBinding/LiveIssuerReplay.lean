-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerLog

/-! # Replaying without rolling back successful credential issuances

The auxiliary state may be reset to any fork point while the credential
issuance log keeps entries from every previously executed pass. This does
not alter a single-pass client's reply distribution, even for an adaptive
client which interleaves issuance and other queries. The equality retains
the whole output and the auxiliary state, not just the marginal log.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket

variable {G1 AuxState Out Index : Type} {L limbs : Nat} {aux : OracleSpec Index}
variable (I : Issuer BLSScalar G1 L) (k : I.K)
variable (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
variable (handler : QueryImpl aux (StateT AuxState ProbComp))

def keepIssuerHistory {α : Type} (previous : IssuedVectors L) (z : α × (AuxState × IssuedVectors L)) :=
  (z.1, z.2.1, z.2.2 ++ previous)

private theorem issuerStep_history (t : Index ⊕ (Fin L → BLSScalar))
    (st : AuxState × IssuedVectors L) (previous : IssuedVectors L) :
    (liveEnrolledIssuer I k signedIndex issuedLimbs handler t).run (st.1, st.2 ++ previous) =
      keepIssuerHistory previous <$> (liveEnrolledIssuer I k signedIndex issuedLimbs handler t).run st := by
  cases t with
  | inl a => simp [liveEnrolledIssuer, StateT.run, keepIssuerHistory]
  | inr m =>
    change (do
      let (reply, log) ← (singleEnrollmentSignImpl I k signedIndex issuedLimbs (.inr m)).run (st.2 ++ previous)
      pure (reply, st.1, log)) = keepIssuerHistory previous <$> (do
      let (reply, log) ← (singleEnrollmentSignImpl I k signedIndex issuedLimbs (.inr m)).run st.2
      pure (reply, st.1, log))
    rw [singleEnrollment_credentialReply, singleEnrollment_credentialReply]
    cases he : matchesIssuedDeviceValues signedIndex issuedLimbs m <;> cases hs : I.sign k m <;>
      simp [keepIssuerHistory]


/-- In a replay, replacing the initial issuer log by the same log followed by
any previous history changes only the final issuer log, by that exact suffix. -/
theorem liveEnrolledIssuer_history (p : OracleComp (aux + SignSpec BLSScalar G1 L) Out)
    (st : AuxState × IssuedVectors L) (previous : IssuedVectors L) :
    (simulateQ (liveEnrolledIssuer I k signedIndex issuedLimbs handler) p).run (st.1, st.2 ++ previous) =
      keepIssuerHistory previous <$> (simulateQ (liveEnrolledIssuer I k signedIndex issuedLimbs handler) p).run st := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure _ => simp [keepIssuerHistory]
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [issuerStep_history I k signedIndex issuedLimbs handler t st previous, bind_map_left]
    apply congrArg
    funext z
    exact ih z.1 z.2

/-- In particular, a client replayed with an empty branch-local log and one
replayed with the full physical history give identical public and auxiliary
outputs. Their reported logs differ by precisely the supplied prior history. -/
theorem liveEnrolledIssuer_replay (p : OracleComp (aux + SignSpec BLSScalar G1 L) Out)
    (forkState : AuxState) (previous : IssuedVectors L) :
    (simulateQ (liveEnrolledIssuer I k signedIndex issuedLimbs handler) p).run (forkState, previous) =
      keepIssuerHistory previous <$>
        (simulateQ (liveEnrolledIssuer I k signedIndex issuedLimbs handler) p).run (forkState, []) := by
  simpa only [List.nil_append] using
    liveEnrolledIssuer_history I k signedIndex issuedLimbs handler p (forkState, []) previous

end DeviceBinding.CanonicalFourSlot
