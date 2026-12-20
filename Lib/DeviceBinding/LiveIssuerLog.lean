-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PreNonceIssuance

/-! # A live BBS issuer for one device enrollment

After the request nonce is known, a client can interleave credential requests
with any stateful auxiliary oracle, including presentation queries. Only the
issuer can extend its log. It uses the original eligibility and signing rules.
The complete log can be passed from one replay to the next independently of
the initial auxiliary state chosen for that pass.
-/

namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket

variable {G1 AuxState Out Index : Type} {L limbs : Nat} {aux : OracleSpec Index}
variable (I : Issuer BLSScalar G1 L) (k : I.K)
variable (signedIndex : Fin limbs → Fin L) (issuedLimbs : List Nat)
variable (handler : QueryImpl aux (StateT AuxState ProbComp))

abbrev IssuedVectors (L : Nat) := List (Fin L → BLSScalar)

/-- Auxiliary requests share their own state. BBS requests are answered by
the actual single-enrollment issuer and preserve the auxiliary state. -/
def liveEnrolledIssuer : QueryImpl (aux + SignSpec BLSScalar G1 L)
    (StateT (AuxState × IssuedVectors L) ProbComp)
  | .inl a => fun st => do
      let (reply, next) ← (handler a).run st.1
      pure (reply, next, st.2)
  | .inr m => fun st => do
      let (reply, log) ← (singleEnrollmentSignImpl I k signedIndex issuedLimbs (.inr m)).run st.2
      pure (reply, st.1, log)

/-- A successful credential query records the entire vector, including a
duplicate issuance. A rejected or unsuccessful request leaves the log alone. -/
theorem singleEnrollment_credentialReply (m : Fin L → BLSScalar) (initial : IssuedVectors L) :
    (singleEnrollmentSignImpl I k signedIndex issuedLimbs (.inr m)).run initial =
      if matchesIssuedDeviceValues signedIndex issuedLimbs m then
        match I.sign k m with
        | some sig => pure (some sig, m :: initial)
        | none => pure (none, initial)
      else pure (none, initial) := by
  cases he : matchesIssuedDeviceValues signedIndex issuedLimbs m <;>
    cases hs : I.sign k m <;> simp [singleEnrollmentSignImpl, signImpl, he, hs]

/-- Precisely a newly issued prefix can be added to the reverse-chronological
log. No assumption is made about the provenance of the initial log. -/
def EnrollmentLogExtends (initial final : IssuedVectors L) : Prop :=
  ∃ fresh, final = fresh ++ initial ∧
    ∀ m ∈ fresh, matchesIssuedDeviceValues signedIndex issuedLimbs m = true ∧ (I.sign k m).isSome

theorem liveEnrolledIssuer_extends
    (p : OracleComp (aux + SignSpec BLSScalar G1 L) Out)
    (st : AuxState × IssuedVectors L) (z : Out × (AuxState × IssuedVectors L))
    (hz : z ∈ support ((simulateQ (liveEnrolledIssuer I k signedIndex issuedLimbs handler) p).run st)) :
    EnrollmentLogExtends I k signedIndex issuedLimbs st.2 z.2.2 := by
  induction p using OracleComp.inductionOn generalizing st with
  | pure _ =>
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst z
    exact ⟨[], rfl, by simp⟩
  | query_bind t next ih =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, mem_support_bind_iff] at hz
    obtain ⟨mid, hm, hz⟩ := hz
    obtain ⟨fresh, hlog, hvalid⟩ := ih mid.1 mid.2 hz
    cases t with
    | inl a =>
      change mid ∈ support (do
        let (reply, next) ← (handler a).run st.1
        pure (reply, next, st.2)) at hm
      rw [mem_support_bind_iff] at hm
      simp only [support_pure, Set.mem_singleton_iff] at hm
      obtain ⟨_, _, rfl⟩ := hm
      exact ⟨fresh, hlog, hvalid⟩
    | inr m =>
      change mid ∈ support (do
        let (reply, log) ← (singleEnrollmentSignImpl I k signedIndex issuedLimbs (.inr m)).run st.2
        pure (reply, st.1, log)) at hm
      rw [singleEnrollment_credentialReply] at hm
      by_cases he : matchesIssuedDeviceValues signedIndex issuedLimbs m = true
      · cases hs : I.sign k m with
        | none =>
          simp only [he, ite_true, hs, pure_bind, support_pure, Set.mem_singleton_iff] at hm
          subst mid
          exact ⟨fresh, hlog, hvalid⟩
        | some sig =>
          simp only [he, ite_true, hs, pure_bind, support_pure, Set.mem_singleton_iff] at hm
          subst mid
          refine ⟨fresh ++ [m], by simpa using hlog, ?_⟩
          intro v hv
          rcases List.mem_append.mp hv with hold | hlast
          · exact hvalid v hold
          · have hv' : v = m := by simpa using hlast
            subst v
            exact ⟨he, by simp [hs]⟩
      · rw [ite_eq_right he] at hm
        simp only [pure_bind, support_pure, Set.mem_singleton_iff] at hm
        subst mid
        exact ⟨fresh, hlog, hvalid⟩

theorem liveEnrolledIssuer_valid
    (p : OracleComp (aux + SignSpec BLSScalar G1 L) Out)
    (st : AuxState × IssuedVectors L) (z : Out × (AuxState × IssuedVectors L))
    (initial : ∀ m ∈ st.2, matchesIssuedDeviceValues signedIndex issuedLimbs m = true ∧ (I.sign k m).isSome)
    (hz : z ∈ support ((simulateQ (liveEnrolledIssuer I k signedIndex issuedLimbs handler) p).run st)) :
    ∀ m ∈ z.2.2, matchesIssuedDeviceValues signedIndex issuedLimbs m = true ∧ (I.sign k m).isSome := by
  obtain ⟨fresh, hlog, hvalid⟩ := liveEnrolledIssuer_extends I k signedIndex issuedLimbs handler p st z hz
  intro m hm
  rw [hlog, List.mem_append] at hm
  exact hm.elim (hvalid m) (initial m)

section Scope

variable {Tom : Type} {coreCount : Nat} {cfg : TransferConfig}
variable {codec : DeviceCanonicalCodecs G1 Tom limbs cfg.reps coreCount}
variable [AddCommGroup G1] [Module BLSScalar G1] {Q : P256Point}
variable {pg : PedGens G1} (scalar : Fin 3 → ScalarVerifierPort Out) (core : ScalarCorePort (scalar 0) I pg)

/-- Every successful record in a post-nonce client's full issuance log is
for the enrolled device, at the exact signed positions of the accepted output.
The auxiliary handler may itself be stateful and the client is adaptive. -/
theorem liveEnrolledIssuer_scope (enrollment : DeviceEnrollment cfg.bx Q)
    (p : OracleComp (aux + SignSpec BLSScalar G1 L) Out)
    (st : AuxState × IssuedVectors L) (z : Out × (AuxState × IssuedVectors L))
    (initial : ∀ m ∈ st.2, matchesIssuedDeviceValues signedIndex enrollment.issuedLimbs m = true ∧
      (I.sign k m).isSome)
    (hz : z ∈ support ((simulateQ (liveEnrolledIssuer I k signedIndex enrollment.issuedLimbs handler) p).run st))
    (hlen : (core.committedIndexes ((scalar 0).statement z.1)).length = coreCount)
    (hposition : ∀ j, (core.committedIndexes ((scalar 0).statement z.1))[(codec.request.corePosition j).val]'
      (by simpa only [hlen] using (codec.request.corePosition j).isLt) = signedIndex j) :
    SingleEnrollmentIssuances (codec := codec) scalar pg core enrollment (enrolledIssuerLog I k Q z.2.2) z.1 :=
  enrolledIssuerLog_scope k pg scalar core enrollment z.2.2 signedIndex
    (fun m hm => (liveEnrolledIssuer_valid I k signedIndex enrollment.issuedLimbs handler p st z initial hz m hm).1)
    z.1 hlen hposition

end Scope

end DeviceBinding.CanonicalFourSlot
