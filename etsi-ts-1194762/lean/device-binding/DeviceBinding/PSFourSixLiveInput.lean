-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourHolderPorts
import DeviceBinding.PSFourSixFirst
import DeviceBinding.PSDateClient

/-! # The registered source can be read using holder information

A proof that the wallet's typed inputs do not need to include the
issuer secret or the issuance log. We also check the configuration
is fixed across nonces. -/

namespace DeviceBinding.PSFour.Six
open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 420000
set_option maxRecDepth 9000
variable (p : Parameters) (n : Nonce)
local notation "Base" => Parameters.base p policy.readDisclosed n
local notation "Codec" => G9.deviceCodec Base
local notation "S" => setup p n

local notation "Output" => RegisteredWireOutput Base date p.pm p.digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "D" => runtimeDevicePort Base O
variable (o : RegisteredWireOutput (p.base policy.readDisclosed n) date p.pm p.digest)

open G2
variable (sk : PS.Secret BLSScalar 6)
    (d : {s : P256Scalar // s ≠ 0}) (h : {b : BlsG1 // b ≠ 0})
    (r : Fin 6 → BLSScalar) (ρ : BLSScalarˣ) (t : BLSScalar) (mask : PS.Secrets BLSScalar 6 6)
local notation "pk" => PS.publicKey p.bp₂ sk
local notation "sig" => PS.sign sk (messages d) h.val
local notation "pts" => PS.blind sig (ρ : BLSScalar) t
local notation "word" => G2.scalarAnswer
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

noncomputable def ports : HolderPorts S where
  nonce := o.scalarResult.dateStatement.nonce
  dateProof := o.scalarResult.dateProof
  nym := o.scalarResult.pseudonymStatement.nym
  pmProof := o.scalarResult.pseudonymProof
  message := (D).statement o
  first := (D).first o
  response := (D).response o

theorem fixed (n' : Nonce) : setup p n = setup p n' := by rfl

variable (base : {b : BlsG1 // b ≠ 0}) (v : BLSScalarˣ)

def signingPoint : {b : BlsG1 // b ≠ 0} :=
  ⟨(v : BLSScalar) • base.val,smul_ne_zero v.ne_zero base.property⟩

noncomputable def issued : PSDate.Holder 6 RawIssuerMessage :=
  (config p).toConfig.issuedHolder base (rawMessages d) sk v

theorem issued_eq : issued p sk d base v =
    PSDate.Holder.mk pk (rawMessages d) (PS.sign sk (messages d) (signingPoint base v).val) := by
  unfold issued PSDate.Config.issuedHolder
  change PSDate.Holder.mk pk (rawMessages d)
    (PS.sign sk (policy.encode ∘ rawMessages d) (signingPoint base v).val) = _
  rw [show policy.encode ∘ rawMessages d = messages d from raw_encode d]

theorem query_eq :
    (ports p n o).announcement (issued p sk d base v) ρ t mask e =
      precommit p n o sk d (signingPoint base v) ρ t mask e := by
  rw [issued_eq]
  have hs : (ports p n o).statement (PSDate.Holder.mk pk (rawMessages d)
      (PS.sign sk (messages d) (signingPoint base v).val)) = coreStatement p n o sk := by
    obtain ⟨c,u⟩ := retained p n o
    have shown : policy.encode ∘ rawMessages d ∘ (Fin.elim0 : Fin 0 → Fin 6) =
        (fun j : Fin 0 => policy.encode (Fin.elim0 j)) := by
      funext i; exact Fin.elim0 i
    unfold coreStatement
    rw [c,u,← shown]
    rfl
  unfold HolderPorts.announcement precommit
  rw [hs]
  rfl

theorem answer_eq (a : FieldWord) :
    (ports p n o).answer (issued p sk d base v) r ρ t mask a =
    packet p n o pk (response sk d (signingPoint base v) r ρ t mask a) := by
  rw [issued_eq]
  obtain ⟨c,u⟩ := retained p n o
  unfold HolderPorts.answer HolderPorts.statement packet
  simp only [c,u,ports,setup,config,show policy.encode ∘ rawMessages d = messages d from raw_encode d]
  have shown : rawMessages d ∘ (Fin.elim0 : Fin 0 → Fin 6) =
      (Fin.elim0 : Fin 0 → RawIssuerMessage) := by funext i; exact Fin.elim0 i
  rw [shown]
  rfl

end DeviceBinding.PSFour.Six
