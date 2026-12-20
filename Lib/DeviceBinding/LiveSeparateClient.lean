-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.LiveIssuerKeyAverage
import DeviceBinding.DerivedAuthentication

/-! # Live issuance for a separate-oracle device client

Issuance can be served before the translation from separate roots and
derivations to the typed verifier. The client can condition its next query on
each credential reply. A presentation-only client embeds by using the left
port and has the same behavior and the same query budgets.
-/
namespace DeviceBinding.CanonicalFourSlot
open OracleComp OracleSpec Socket DeviceBinding.DerivedAuxiliary

variable {G1 Out Index : Type} {L limbs : Nat} {aux : OracleSpec Index}
variable (I : Issuer BLSScalar G1 L) (k : I.K)
variable (positions : Fin limbs → Fin L) (values : List Nat)

def presentationPort (p : OracleComp aux Out) : OracleComp (aux + SignSpec BLSScalar G1 L) Out :=
  simulateQ (fun t => (liftM ((aux + SignSpec BLSScalar G1 L).query (.inl t)) : OracleComp (aux + SignSpec BLSScalar G1 L) _)) p

theorem serving_presentationPort (p : OracleComp aux Out) :
    simulateQ (serveEnrolled I k positions values) (presentationPort p) = p := by
  induction p using OracleComp.inductionOn with
  | pure _ => simp [presentationPort]
  | query_bind t next ih =>
    simp only [presentationPort, simulateQ_bind, simulateQ_spec_query, serveEnrolled]
    exact congrArg (fun f => (liftM (aux.query t) : OracleComp aux _) >>= f) (funext ih)

theorem presentationPort_budget (p : OracleComp aux Out) (cost : Index → Bool)
    (q : Nat) (hq : IsQueryBoundP p (fun t => cost t = true) q) :
    IsQueryBoundP (presentationPort (G1 := G1) (L := L) p)
      (fun t => t.elim cost (fun _ => false) = true) q := by
  unfold presentationPort
  apply IsQueryBoundP.simulateQ_of_step hq
  · intro t h
    exact (isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos)
  · intro t h
    exact (isQueryBoundP_query_iff _ _ 0).2 (fun ht => False.elim (h ht))

abbrev LiveSeparateDeviceProver (limbs reps : Nat) (G1 Out : Type) (L : Nat) :=
  P256Point → OracleComp
    (Source LogicalDeviceKey BindingDigest (DeviceDerivationAddress limbs reps) FieldWord
       (SignedAuxSpec (ByteArray × ByteArray) P256Scalar ByteArray) + SignSpec BLSScalar G1 L) Out

noncomputable def serveSeparateDeviceProver {reps : Nat} (width : Nat)
    (hw : width = 64 ∨ width = 96 ∨ width = 128)
    (p : I.PK → LiveSeparateDeviceProver limbs reps G1 Out L) : SeparateDeviceProver limbs reps Out :=
  fun Q => simulateQ (serveEnrolled I k positions (registeredLimbs width hw Q)) (p (I.pk k) Q)

end DeviceBinding.CanonicalFourSlot
