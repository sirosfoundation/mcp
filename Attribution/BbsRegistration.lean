-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.BbsMixPublic
import DeviceBinding.BbsMixExample
import DeviceBinding.FourWalletSampledRegistration
import DeviceBinding.G9SampledUniform

/-! A public strategy is chosen before key generation. For the six-field
installation each public key changes the checked domain, the context and
the input to the digest. The initial parameter record is a template. -/
namespace DeviceBinding.BbsShows.Mixed
open AcceptedTranscript AcceptedTranscript.G2 AcceptedTranscript.FourWallet
open Star Socket Socket.Credential OracleComp OracleSpec ENNReal BbsVectorPrivacy
open TripleProfile TripleReplay BbsDatePm.Config
open DateComparison.Six (Record Challenge packed packed_injective)
open AnonymousEnrollment MultiUser Pair.Service
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open AcceptedTranscript.G9.Sampled

local notation "zeroNonce" => DateComparison.Six.nonce 0
namespace Installation
variable (I : Installation)

abbrev Public := ConfiguredBbsPublicKey (I.config zeroNonce).setup

def rekey (suffix : Octets) (pk : I.Public) : Installation where
  config := fun _ => { I.config zeroNonce with
    issuer := pk
    context := DateComparison.Six.contextBbs pk.point ++ suffix }
  order := fun _ => I.order zeroNonce
  cyclic := fun _ => I.cyclic zeroNonce
  digest := I.digest

/-- Neither the step program nor the final prover receives the key scalar. -/
structure Strategy (n : ℕ) where
  prover : UnfAdv Addr FieldWord BLSScalar BlsG1 BLSScalar Challenge Submitted I.Public 6
  steps : List ((interface I.eligible).Step n prover.St)
  first : prover.St

variable {I} {n : ℕ}
def Strategy.schedule (b : I.Strategy n) (cap : Port.Caps) :
    Schedule I.eligible n b.prover.St := ⟨b.steps,b.first,cap⟩

variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
  (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
  (W : ∀ i : Installation, i.Strategy n) (cap : Port.Caps) (q : ℕ)

noncomputable def client (i : Installation) :=
  i.program e (W i).prover ((W i).schedule cap) q (i.config zeroNonce).issuer

noncomputable def sampledProgram (I : Installation) (suffix : Octets) (pk : I.Public) :=
  client e W cap q (I.rekey suffix pk)

theorem sampled_calls (I : Installation) (suffix : Octets) (pk : I.Public) :
    IsQueryBoundP (sampledProgram e W cap q I suffix pk)
      (fun u => u.isRight = true) (cap.issues + cap.corruptions + 1) := by
  let i := I.rekey suffix pk
  exact calls e (i.config zeroNonce) (W i).prover i.eligible
    ((W i).schedule cap) i.packet q (i.config zeroNonce).issuer
end Installation

variable (p : Parameters)
abbrev Key := ConfiguredBbsSigningKey (registered p).setup
noncomputable def install (k : Key p) : Parameters := p.replaceIssuer zeroNonce k

theorem rebuild (k : Key p) :
    data (install p k) = (data p).rekey (scope p) k.publicKey ∧
    (install p k).signingKey zeroNonce = k ∧
    (registered (install p k)).issuer.point = k.publicKey.point ∧
    (registered (install p k)).context =
      DateComparison.Six.contextBbs k.publicKey.point ++ scope p ∧
    (registered p).setup.domainAt k.publicKey.point = some (install p k).domain :=
  ⟨rfl,rfl,rfl,rfl,k.domainRead⟩

theorem sampled_live (k : Key p) :
    ∃ (m : Record) (r : BlsG1 × BLSScalar),
      m 2 ≠ m 1 ∧ m 1 = 1 ∧ DatePm.Example.policyOK m ∧
      ((data p).rekey (scope p) k.publicKey).eligible m ∧
      0 < Pr{let z ← sign (install p k) m}[z = some r] := by
  obtain ⟨m,diff,one,ok,g,r,h⟩ := liveDraw (install p k)
  exact ⟨m,r,diff,one,ok,g,(prEvent_pos_iff _ _).mpr ⟨_,h,rfl⟩⟩

/-- A consistency witness for the total-domain premise in the abstract model.
It agrees at both checked template inputs. This is a separate example.
The sampled theorem always uses the supplied hash as given. -/
noncomputable def totalExample : Parameters :=
  {p with
    h2s := fun dst payload => some ((p.h2s dst payload).getD 0)
    zRead := by rw [p.zRead]; rfl
    domainRead := by rw [p.domainRead]; rfl}

theorem example_domain : TotalDomain (registered (totalExample p)).setup :=
  fun _ => rfl

end DeviceBinding.BbsShows.Mixed
