-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourSixSetup

/-! # Reuse of the three parsed plugins

Substitute only the typed credential component. Keep the original
presentation's actual device statement, exact first message and answers,
and both scalar proofs. Every claim here is about typed projections. -/

namespace DeviceBinding.PSFour.Six
open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open G9 CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
variable (p : Parameters) (n : Nonce)
local notation "Base" => Parameters.base p policy.readDisclosed n
local notation "Codec" => G9.deviceCodec Base
local notation "S" => setup p n

local notation "Output" => RegisteredWireOutput Base date p.pm p.digest
local notation "O" => (fun o : Output => RegisteredWireOutput.original o)
local notation "D" => runtimeDevicePort Base O
variable (o : RegisteredWireOutput (p.base policy.readDisclosed n) date p.pm p.digest) (pk : PS.Public BlsG2 6) (auth : PS.Proof BLSScalar BlsG1 6 6)

noncomputable def packet : (S).Packet where
  scalar :=
    { issuer := pk
      commitments := (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments
      disclosed := Fin.elim0
      digest := p.digest (bytes o.output.envelope)
      nonce := o.scalarResult.dateStatement.nonce
      auth := auth
      dateProof := o.scalarResult.dateProof
      nym := o.scalarResult.pseudonymStatement.nym
      pmProof := o.scalarResult.pseudonymProof }
  message := (D).statement o
  first := (D).first o
  response := (D).response o

local notation "R" => packet p n o pk auth

private theorem sameRead {L N limbs : ℕ} (a : BbsEphRequest limbs N L)
    {t : ByteArray} (u : BbsEphOutput (atNonce a t)) :
    (BbsPortStatement.ofNative L N u.bbs.statement).commitments =
      (DeviceCanonicalCodecs.Stmt.decoded (deviceCodec a)
        (toDeviceStmt a u.retained.retained.2.statement)).coreCommitments ∧
    bytes u.envelope = (DeviceCanonicalCodecs.Stmt.decoded (deviceCodec a)
      (toDeviceStmt a u.retained.retained.2.statement)).env := by
  rw [decoded_toDeviceStmt]
  constructor
  · have hb := congrArg Agm.Bbs.Stmt.C (readBbsVerifierInput_fitsPort u.bbsRead).2
    exact List.ofFn_injective (hb.trans (readBbsVerifierInput_commitmentPoints u.bbsRead).symm)
  · have he := (retainConcreteAnnexEnvelope_original u.retained.retentionRead).2.1
    have hh := congrArg bytes he.symm
    rw [bytes_octets] at hh
    exact hh

theorem retained :
    (BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments = (DeviceCanonicalCodecs.Stmt.decoded Codec ((D).statement o)).coreCommitments ∧
    bytes o.output.envelope = (DeviceCanonicalCodecs.Stmt.decoded Codec ((D).statement o)).env :=
  sameRead Base (t := o.request.nonce) o.output

theorem coherent : (S).Coherent R := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := readOriginalScalarPlugins_spec o.scalarRead
  obtain ⟨points,env⟩ := retained p n o
  refine ⟨points,congrArg p.digest env,?_⟩
  change (deviceNonce Base ((D).statement o)).map octets = some o.scalarResult.dateStatement.nonce.val
  rw [portNonce_original]
  exact congrArg some h.symm

theorem plugins :
    (S).C.dateView (R).scalar = o.scalarResult.dateStatement ∧
    (S).C.pmView (R).scalar = o.scalarResult.pseudonymStatement := by
  obtain ⟨_,_,_,_,_,_,_,_,hd,hp,ed,ep,nd,np⟩ := readOriginalScalarPlugins_spec o.scalarRead
  change DateRangePortStatement.mk ((BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments date.position) (p.digest (bytes o.output.envelope))
    o.scalarResult.dateStatement.nonce = _ ∧
    PolynomialPseudonymPortStatement.mk ((BbsPortStatement.ofNative 6 6 o.output.bbs.statement).commitments ∘ p.pm.positions)
      o.scalarResult.pseudonymStatement.nym (p.digest (bytes o.output.envelope))
      o.scalarResult.dateStatement.nonce = _
  constructor
  · rw [← hd,← ed]
  · rw [← hp,← ep,show o.scalarResult.dateStatement.nonce =
      o.scalarResult.pseudonymStatement.nonce from Subtype.ext (nd.trans np.symm)]

end DeviceBinding.PSFour.Six
