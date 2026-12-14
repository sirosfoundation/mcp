-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousIssuerTwoSuccess

namespace DeviceBinding.AnonymousEnrollment.Search.Runtime
open OracleComp OracleSpec SharedShaReplay SharedShaXmd Socket CanonicalFourSlot AcceptedTranscript Rewinding
open SharedShaReplay.AuxiliaryCommon MultiUser MultiUser.DigestSigning SharedShaReplay.AuxiliaryTrials
open ConfiguredRawFamily RegisteredCurves CommonEvidence
open SharedShaReplay.AuxiliaryXmd SharedShaReplay.ShakeFork SharedShaReplay.ShakeFork.Counting
open Signing.ReplayAuxiliary (baseCost)
open scoped Classical

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
variable {L limbs N : Nat} {base : BbsEphRequest limbs N L}

namespace JointRegistration


variable {Nonce GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
variable {root : BbsEphRequest limbs N L}
namespace Deployment

variable (p : Profile) (d : Deployment root Nonce GT) (other : Fin 2 → Fin L → BLSScalar)
variable [DecidableEq GT] (ports : PortsFor d) (wallet : Holder Nonce)
variable [SampleableType Nonce]

/-- Replace only the external verifier source. The rest of the registered
experiment, including key generation and both real issuer calls, is unchanged. -/
def decline : PortsFor d := {ports with read := fun _ _ _ _ _ => pure none}

local notation "sel" => d.two other (d.decline ports) p wallet

omit [SampleableType Nonce] in
private theorem decline_read (t : Parameters) (pk : (sel t).I.PK) (n : Nonce) (wire : ByteArray) :
    let b := sel t
    encodedRegisteredReader b.spec b.I (fun n => (b.encode n).val) b.req b.source p pk n wire =
      pure none := by
  intro b
  have off : b.source p pk (b.encode n).val wire = pure none := by
    change fullEnvelope b.spec ports.configs ports.plan (PK := b.I.PK)
      (fun _ _ _ _ => pure none) p pk (b.encode n).val wire = _
    simp only [fullEnvelope,pure_bind]
  simp only [encodedRegisteredReader,registeredMode1Reader,off,map_pure]
  rfl

/-- Neither the joint registration theorem nor the BBS refusal bound is
sufficient to conclude that an honest presentation will be accepted.
This is a countermodel for *arbitrary* source callbacks. -/
theorem arbitrary_reader_obstruction (S T U V : Nat) :
    Pr{let z ← experiment p S T U V root sel}[d.Retained p other (d.decline ports) wallet
      (retain sel z)] = 0 := by
  have law := (marginal p S T U V root sel).prEvent_eq (d.Retained p other (d.decline ports) wallet)
  rw [prEvent_map, ← traced_original, prEvent_map] at law
  rw [law]
  refine prEvent_eq_zero_of_forall_mem_support _ _ ?_
  rintro ⟨keys,⟨t,view⟩⟩ seen ⟨o,ret,accept⟩
  have reached := single_reached sel p keys ⟨t,view⟩ seen
  rw [mem_support_bind_iff] at reached
  obtain ⟨stage,_,after⟩ := reached
  dsimp only at after ret
  rw [ret] at after
  cases stage with
  | none => simp [registeredFirst] at after
  | some z =>
    obtain ⟨st,n,rs⟩ := z
    simp only [registeredFirst,mem_support_bind_iff] at after
    obtain ⟨⟨wire,logs⟩,_,obs,ho,eq⟩ := after
    rw [support_pure,Set.mem_singleton_iff,Option.some.injEq] at eq
    unfold Original.Accepts at accept
    rw [eq] at accept
    have read := reached_of_simulateQ _ _ ho
    rw [observationRead,decline_read] at read
    simp only [pure_bind,support_pure,Set.mem_singleton_iff] at read
    subst obs
    cases accept

end Deployment
end JointRegistration
end DeviceBinding.AnonymousEnrollment.Search.Runtime
