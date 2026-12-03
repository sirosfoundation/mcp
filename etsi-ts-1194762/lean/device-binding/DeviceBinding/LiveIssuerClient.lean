-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerReplay
import Star.PosRun.Bound

/-! # The public projection of a live credential client

The client has separate ports for issuance and for presentation queries.
The issuer's secret is a parameter of the honest handler only. Erasing its
private history preserves the entire public output and auxiliary state for
every adaptive client, including repeated or refused requests.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket

variable {G1 AuxState Out Index : Type} {L limbs : Nat} {aux : OracleSpec Index}
variable (I : Issuer BLSScalar G1 L) (k : I.K)
variable (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)

def enrolledReply (m : Fin L → BLSScalar) : Option (G1 × BLSScalar) :=
  if matchesIssuedDeviceValues signedIndex issuedLimbs m then I.sign k m else none

def serveEnrolled : QueryImpl (aux + SignSpec BLSScalar G1 L) (OracleComp aux)
  | .inl a => aux.query a
  | .inr m => pure (enrolledReply I k signedIndex issuedLimbs m)

variable (handler : QueryImpl aux (StateT AuxState ProbComp))

private theorem issuerClient_step (t : Index ⊕ (Fin L → BLSScalar)) (st : AuxState × IssuedVectors L) :
    (Prod.map id Prod.fst) <$> (liveEnrolledIssuer I k signedIndex issuedLimbs handler t).run st =
      (simulateQ handler (serveEnrolled I k signedIndex issuedLimbs t)).run st.1 := by
  cases t with
  | inl a =>
    simp [serveEnrolled, liveEnrolledIssuer, StateT.run]
  | inr m =>
    change (Prod.map id Prod.fst) <$> (do
      let (reply, log) ← (singleEnrollmentSignImpl I k signedIndex issuedLimbs (.inr m)).run st.2
      pure (reply, st.1, log)) = (simulateQ handler (pure (enrolledReply I k signedIndex issuedLimbs m))).run st.1
    rw [singleEnrollment_credentialReply]
    cases he : matchesIssuedDeviceValues signedIndex issuedLimbs m <;> cases hs : I.sign k m <;>
      simp [enrolledReply, he, hs]

theorem liveEnrolledIssuer_public (p : OracleComp (aux + SignSpec BLSScalar G1 L) Out)
    (st : AuxState × IssuedVectors L) :
    (Prod.map id Prod.fst) <$> (simulateQ (liveEnrolledIssuer I k signedIndex issuedLimbs handler) p).run st =
      (simulateQ handler (simulateQ (serveEnrolled I k signedIndex issuedLimbs) p)).run st.1 := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    rw [← issuerClient_step I k signedIndex issuedLimbs handler t st, bind_map_left]
    apply congrArg
    funext z
    exact ih z.1 z.2

/-- Serving credential requests internally preserves any budget on the
presentation interface. Its signing calls have their own budget. -/
theorem serveEnrolled_budget (p : OracleComp (aux + SignSpec BLSScalar G1 L) Out)
    (cost : Index → Bool) (q : Nat)
    (hq : IsQueryBoundP p (fun t => t.elim cost (fun _ => false) = true) q) :
    IsQueryBoundP (simulateQ (serveEnrolled I k signedIndex issuedLimbs) p) (fun t => cost t = true) q := by
  refine IsQueryBoundP.simulateQ_of_step hq (fun t ht => ?_) (fun t ht => ?_)
  · cases t with
    | inl a => exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
    | inr m => exact Bool.noConfusion ht
  · cases t with
    | inl a => exact (isQueryBoundP_query_iff _ _ 0).2 (fun h => False.elim (ht h))
    | inr m => exact isQueryBoundP_pure _ _ 0

end DeviceBinding.CanonicalFourSlot
