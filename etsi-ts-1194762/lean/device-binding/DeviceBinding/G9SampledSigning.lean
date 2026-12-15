-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0


import DeviceBinding.G9SampledRegistration
import DeviceBinding.AnonymousTwoEnrollmentIssuance

/-! # The registered key and the actual guarded BBS signing equation
The signing exponent is an input function. Neither the issuer secret nor
the selected exponent is an input to the prover's second phase. -/

namespace DeviceBinding.AcceptedTranscript.G9.Sampled
open Socket OracleComp CanonicalFourSlot AnonymousEnrollment

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {L : Nat} {setup : BbsIssuerSetup L}
  (sk : ConfiguredBbsSigningKey setup)
  (e : BLSScalar → BLSScalar → (Fin L → BLSScalar) → BLSScalar)

noncomputable def guardedSign (m : Fin L → BLSScalar) : Option (BlsG1 × BLSScalar) :=
  checkedBbsSign setup.generators sk.domain sk.scalar (e sk.scalar sk.domain m) m

theorem guardedSign_sound (m : Fin L → BLSScalar) (sig : BlsG1 × BLSScalar)
    (accepted : guardedSign sk e m = some sig) :
    sig.2 = e sk.scalar sk.domain m ∧ sig.2 ≠ 0 ∧ sk.scalar + sig.2 ≠ 0 ∧
    SigEq setup.generators sk.domain sk.scalar m sig.1 sig.2 := by
  classical
  unfold guardedSign checkedBbsSign at accepted
  dsimp only at accepted
  split at accepted
  · contradiction
  next guards =>
    push Not at guards
    obtain ⟨secret,exponent,denom,nonzero⟩ := guards
    obtain rfl := Option.some.inj accepted
    exact ⟨rfl,exponent,denom,(checkedBbsSign_success setup.generators sk.domain sk.scalar
      (e sk.scalar sk.domain m) m secret exponent denom nonzero).2⟩

variable {limbs N k : Nat} (base : BbsEphRequest limbs N L)
  (date : DateRangePortConfig N) (pm : PolynomialPseudonymPortConfig N k)
  (digest : ByteArray → BindingDigest) (bp2 : BlsG2)
  (key : ConfiguredBbsSigningKey (base.issuerSetup bp2))
local notation "Output" => RegisteredWireOutput (register base bp2 key.publicKey) date pm digest

theorem read_domain (o : Output) :
    o.output.bbs.statement.domain = key.domain := by
  have eq : o.output.configuredPublicKey bp2 = key.publicKey :=
    ConfiguredBbsPublicKey.eq_iff_point.mpr rfl
  exact congrArg ConfiguredBbsPublicKey.domain eq

theorem issued_sigEq (o : Output)
    (gen : ProbComp (ConfiguredBbsSigningKey (base.issuerSetup bp2)))
    (policy : RegisteredIssuerPolicy L) (raw : Fin L → RawIssuerMessage)
    (sig : BlsG1 × BLSScalar)
    (issued : policy.issue ((base.issuerSetup bp2).issuerModel gen id (fun a => guardedSign a e))
      key raw = some sig) :
    policy.admits raw ∧ o.output.bbs.issuer = key.scalar • bp2 ∧
    SigEq base.generators o.output.bbs.statement.domain key.scalar
      (fun i => policy.encode (raw i)) sig.1 sig.2 := by
  obtain ⟨ok,signed⟩ := (policy.issue_some _ _ _ _).mp issued
  refine ⟨ok,o.output.issuer,?_⟩
  rw [read_domain base date pm digest bp2 key o]
  exact (guardedSign_sound key e (fun i => policy.encode (raw i)) sig signed).2.2.2

end DeviceBinding.AcceptedTranscript.G9.Sampled
