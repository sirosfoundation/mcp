-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerPolicy

/-! # Forwarding eligible credential requests to an external signing oracle

The reduction only receives the BBS public key and an ordinary issuer port.
Requests are filtered on public registration values. The physical signer's log
persists across all client queries. For a signature under the issuer's domain,
an off-policy extracted vector therefore satisfies the original scalar
signature game's exact freshness condition.
-/
namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket ENNReal

variable {G1 Out : Type} {L limbs : Nat}
local notation "Ports" => (unifSpec + SignSpec BLSScalar G1 L)
variable (positions : Fin limbs → Fin L) (values : List Nat)

def forwardEnrollment : QueryImpl Ports (OracleComp Ports)
  | .inl n => (unifSpec + SignSpec BLSScalar G1 L).query (.inl n)
  | .inr m => if matchesIssuedDeviceValues positions values m then (unifSpec + SignSpec BLSScalar G1 L).query (.inr m) else pure none

variable (I : Issuer BLSScalar G1 L) (k : I.K)

theorem forwardEnrollment_run (p : OracleComp Ports Out) (history : IssuedVectors L) :
    (simulateQ (signImpl I k) (simulateQ (forwardEnrollment positions values) p)).run history =
      (simulateQ (singleEnrollmentSignImpl I k positions values) p).run history := by
  induction p using OracleComp.inductionOn generalizing history with
  | pure _ => simp
  | query_bind t next ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have step : simulateQ (signImpl I k) (forwardEnrollment positions values t) =
        singleEnrollmentSignImpl I k positions values t := by
      cases t with
      | inl n => simp [forwardEnrollment, singleEnrollmentSignImpl]
      | inr m =>
        cases h : matchesIssuedDeviceValues positions values m <;>
          simp [forwardEnrollment, singleEnrollmentSignImpl, h]
    rw [step]
    exact bind_congr (fun z => ih z.1 z.2)

variable [AddCommGroup G1] [Module BLSScalar G1]

/-- At the issuer's own domain, a valid extracted off-policy signature in an
adaptive experiment wins the standard BBS forgery game. No issuance timing
condition is used. A signature under a different domain requires a separate
domain-binding premise before this result can apply. -/
theorem enrolledOffPolicyForge_le (sg : SigGens G1 L)
    (eligible : I.PK → List Nat)
    (R : I.PK → OracleComp Ports ((Fin L → BLSScalar) × G1 × BLSScalar)) :
    Pr{let z ← (do
      let k ← I.keyGen
      let (out, _) ← (simulateQ (singleEnrollmentSignImpl I k positions (eligible (I.pk k))) (R (I.pk k))).run []
      pure (k, out))}[
      SigEq sg (I.dom (I.pk z.1)) (I.sk z.1) z.2.1 z.2.2.1 z.2.2.2 ∧
        OffPolicy (I := I) z.1 positions (eligible (I.pk z.1)) (I.dom (I.pk z.1)) z.2.1] ≤
      Pr{let b ← (forgeExp I sg (fun pk => simulateQ (forwardEnrollment positions (eligible pk)) (R pk)))}[b = true] := by
  classical
  let joint := do
    let k ← I.keyGen
    let z ← (simulateQ (singleEnrollmentSignImpl I k positions (eligible (I.pk k))) (R (I.pk k))).run []
    pure (k, z)
  let valid := fun (z : I.K × (((Fin L → BLSScalar) × G1 × BLSScalar) × IssuedVectors L)) =>
    SigEq sg (I.dom (I.pk z.1)) (I.sk z.1) z.2.1.1 z.2.1.2.1 z.2.1.2.2
  have bound := prEvent_mono_of_support joint
    (fun z => valid z ∧ OffPolicy (I := I) z.1 positions (eligible (I.pk z.1)) (I.dom (I.pk z.1)) z.2.1.1)
    (fun z => valid z ∧ z.2.1.1 ∉ z.2.2) (by
      intro sample hs hw
      obtain ⟨k, _, hz⟩ := (mem_support_bind_iff _ _ _).mp hs
      obtain ⟨z, hlog, he⟩ := (mem_support_bind_iff _ _ _).mp hz
      simp only [support_pure, Set.mem_singleton_iff] at he
      subst sample
      refine ⟨hw.1, ?_⟩
      intro hm
      have yes := singleEnrollmentSignImpl_supported I k positions (eligible (I.pk k)) (R (I.pk k)) []
        (by simp) z hlog z.1.1 hm
      have no := hw.2.resolve_left (by simp)
      exact Bool.noConfusion (yes.1.symm.trans no))
  simpa only [forgeExp, forwardEnrollment_run, joint, valid, prEvent_norm, decide_eq_true_eq] using bound

end DeviceBinding.CanonicalFourSlot
