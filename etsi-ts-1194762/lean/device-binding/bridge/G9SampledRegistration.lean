-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointForward

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork ConfiguredRawFamily
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1200000
set_option maxRecDepth 8200

namespace Sampled

variable {limbs n L : ℕ} {State : Type}

/-- The external experiment samples an admissible scalar. Its client
receives only the public point and the original table. -/
abbrev Secret (bp2 : BlsG2) := {x : BLSScalar // (x • bp2 : BlsG2).val ≠ 0}
abbrev PublicPoint := {p : BlsG2 // p.val ≠ 0}

def publicKey (bp2 : BlsG2) (x : Secret bp2) : PublicPoint :=
  ⟨x.val • bp2, x.property⟩

def wire (pk : PublicPoint) := octets (encodeBlsG2Point pk.val.val)

def credential (cred : AnnexCredentialRequest) (pk : PublicPoint) :=
  {cred with issuerKey := wire pk}

variable (base : BbsEphRequest limbs n L) (bp2 : BlsG2)

def registered (pk : PublicPoint) :=
  {base with issuer := pk.val, scope := {base.scope with issuerKey := wire pk}}

def material (x : Secret bp2) : Material (registered base (publicKey bp2 x)) bp2 :=
  ⟨x.val,x.property,rfl,rfl⟩

variable (keys : ProbComp (Secret bp2)) (pol : RegisteredIssuerPolicy L)
    (sign : Signing L) (pre : PublicPoint → Before L State)

def domain (H : PublicSHA) (pk : PublicPoint) : Nat :=
  bbsScalarView (toFieldWord (fixedExpand H
    (bytes (configuredDomainPayload (registered base pk))) issuerDomainTag))

/-- Each externally fixed table gives an issuer game. In particular
the signer uses the same three domain reads as the public setup. -/
def issuer (H : PublicSHA) : Issuer BLSScalar BlsG1 L where
  K := Secret bp2
  keyGen := keys
  PK := PublicPoint
  pk := publicKey bp2
  sk := Subtype.val
  dom := fun pk => domain base H pk
  sign := fun x xs => run (sign x.val (domain base H (publicKey bp2 x)) xs) H

variable (x : Secret bp2)
local notation "P" => publicKey bp2 x
local notation "R" => registered base P
local notation "Init" => setup R bp2 (material base bp2 x) pol sign (pre P)

theorem setup_identity (H : PublicSHA) (template : AnnexPresentationRequest)
    (cred : AnnexCredentialRequest) :
    let a := run Init H
    let r := requestAt template (credential cred P) a
    let cfg := atSetup R template (credential cred P) a
    (r.credentials.head?).map (·.issuerKey) = some (wire P) ∧
    NamesSchema r base.scope.issuerSchema H ∧ cfg.scope.context = r.context ∧
    cfg.issuer = (P).val ∧ cfg.scope.issuerKey = wire P ∧
    configuredDomainPayload cfg =
      bbsDomainPayload (wire P) (frameCredentialHeader L base.scope.issuerSchema) base.generators ∧
    a.domain = domain base H P ∧
    cfg.hashToScalar bbsDomainDst (configuredDomainPayload cfg) =
      some ((issuer base bp2 keys sign H).dom P) := by
  have law := setup_names R bp2 (material base bp2 x) pol sign (pre P) template (credential cred P) H
  exact ⟨rfl,law.1,law.2.1,rfl,rfl,law.2.2.1,congrArg Record.domain
    (setup_exact R bp2 (material base bp2 x) pol sign (pre P) H),law.2.2.2⟩

theorem setup_forward (H : PublicSHA) :
    let I := issuer base bp2 keys sign H
    let a := run Init H
    (simulateQ (signImpl I x) (forwardSetup R pol (pre P) H)).run [] =
      pure (a,encodedLog pol a.signed) := by
  intro I a
  let name := H (registeredSchemaAddress (R).scope.issuerSchema)
  let d := bbsScalarView (toFieldWord (fixedExpand H (bytes (configuredDomainPayload R)) issuerDomainTag))
  have law := forward_world pol H (sign x.val d) I x (fun _ => rfl) (pre P name d) []
  change (simulateQ (signImpl I x) (forwardRun pol H (pre P name d) [])).run [] = _ at law
  simp only [forwardSetup, simulateQ_bind, StateT.run_bind, simulateQ_pure]
  rw [law,pure_bind]
  unfold a
  rw [setup_exact]
  rfl

end Sampled
end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
