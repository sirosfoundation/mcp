-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G2FourAccept
import DeviceBinding.G2BbsWideSampler

/-! # Count a missing presentation or a rejecting byte verifier as one failure -/

namespace DeviceBinding.AcceptedTranscript.G2

open OracleComp OracleSpec

/-- Execute the holder, frame any returned output, and run the actual verifier using
the holder's resulting cache. A holder abort gives an immediate rejection. -/
def checkReturned {A C : Type} (run : ProbComp (Option A × C)) (verify : A → C → ProbComp (Bool × C)) :
    ProbComp (Bool × C) := run >>= fun z => match z.1 with
    | none => pure (false, z.2)
    | some a => verify a z.2

/-- When re-verification of every returned tuple accepts without changing its cache,
counting byte-verifier rejections gives exactly the original abort probability. -/
theorem checkReturned_failure {A C : Type} (run : ProbComp (Option A × C))
    (verify : A → C → ProbComp (Bool × C))
    (checked : ∀ a cache, (some a, cache) ∈ support run → verify a cache = pure (true, cache)) :
    Pr{let z ← checkReturned run verify}[z.1 = false] = Pr{let z ← run}[z.1 = none] := by
  let flag := fun z : Option A × C => (z.1.isSome, z.2)
  have law : EvalDistEq (checkReturned run verify) (flag <$> run) := by
    unfold checkReturned
    rw [map_eq_bind_pure_comp]
    apply EvalDistEq.bind_congr_of_support
    rintro ⟨_ | a,cache⟩ hs
    · rfl
    · change EvalDistEq (verify a cache) (pure (true, cache))
      rw [checked a cache hs]
  rw [law.prEvent_eq, prEvent_map]
  apply prEvent_congr
  rintro ⟨_ | a, cache⟩ <;> simp [flag]


open CanonicalFourSlot Socket ENNReal
set_option exponentiation.threshold 1024
set_option maxRecDepth 8000

variable {L N U k : Nat} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L N U k TomPoint cfg)
variable {base : BbsEphRequest h.deviceContext.stmt.commitments.length N L}
variable (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (bp2 : BlsG2) (digest : ByteArray → BindingDigest)
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)

/-- Serialize a returned holder tuple, then run the original four-entry verifier on those bytes.
An unsuccessful serialization returns false. -/
noncomputable def verifyFramedOutput (a : h.Output) (cache : h.Cache) : ProbComp (Bool × h.Cache) :=
  match frameHolderOutput h ctx a with
  | none => pure (false,cache)
  | some (env,input) => (verifyHonestWire (profile := .sharedBit) (base := holderVerifierBase cfg base)
      (date := h.dateCfg) (pm := h.pseudonymCfg) digest pairing bp2
      (deviceSignatureRepresentative ∘ h.deviceContext.digest) ctx.request env input).run cache

theorem verifyFramedOutput_on_return
    (reg : HolderRegistration h ctx bp2 digest) (bounds : HolderWireBounds h ctx)
    (x : BLSScalar) (adm : h.Admitted x) (start finish : h.Cache) (out : h.Output)
    (ret : (some out,finish) ∈ support ((fourEntryHolder h).run start)) :
    verifyFramedOutput h ctx bp2 digest pairing out finish = pure (true,finish) := by
  obtain ⟨b,d,p,v⟩ := out
  obtain ⟨env,input,emitted,verified⟩ := fourEntryHolder_frame_reverifies h ctx bp2 digest pairing reg bounds
    x adm start finish b d p v ret
  unfold verifyFramedOutput
  rw [emitted]
  exact verified

/-- End-to-end failure is the probability that the honest wallet aborts. This identity
also holds with a nonempty starting cache, even when its abort probability is large. -/
theorem fourEntryVerification_failure_eq
    (reg : HolderRegistration h ctx bp2 digest) (bounds : HolderWireBounds h ctx)
    (x : BLSScalar) (adm : h.Admitted x) (start : h.Cache) :
    Pr{let z ← checkReturned ((fourEntryHolder h).run start) (verifyFramedOutput h ctx bp2 digest pairing)}[z.1 = false] =
      Pr{let z ← (fourEntryHolder h).run start}[z.1 = none] :=
  checkReturned_failure _ _ (fun a cache ha =>
    verifyFramedOutput_on_return h ctx bp2 digest pairing reg bounds x adm start cache a ha)

/-- For an initially empty ROM the same explicit retry and masking budgets bound a missing
presentation or an actual verifier rejection on the produced bytes. -/
theorem fourEntryVerification_failure_le
    (reg : HolderRegistration h ctx bp2 digest) (bounds : HolderWireBounds h ctx)
    (x : BLSScalar) (adm : h.Admitted x) (signerTail : ℝ≥0∞)
    (hRetry : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      SharedBitLocalPrivacy.retryFailure h.deviceContext h.deviceWitness
        (SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← checkReturned ((fourEntryHolder h).run (fun _ => none)) (verifyFramedOutput h ctx bp2 digest pairing)}[z.1 = false] ≤ h.abortLoss signerTail := by
  rw [fourEntryVerification_failure_eq h ctx bp2 digest pairing reg bounds x adm]
  exact fourEntryHolder_abort_le_of_retry h x adm signerTail hRetry


/-- Use independent 48-octet BBS draws for the actual four-entry byte experiment.
The extra sampler term is paid once, regardless of the configured number of retries. -/
theorem fourEntryWideVerification_failure_le
    (reg : HolderRegistration h ctx bp2 digest) (bounds : HolderWireBounds h ctx)
    (x : BLSScalar) (adm : h.Admitted x) (signerTail : ℝ≥0∞)
    (hDigest : ∀ rho : Fin h.deviceContext.stmt.commitments.length → TomScalar,
      let T := SharedBitLocalPrivacy.tomValues h.deviceContext h.deviceWitness rho
      let α := zeroRepresentativeMass (h.deviceContext.message T) h.deviceContext.digest
      (α + SignatureRetry.chordBudget * (1 - α)) ^ h.deviceContext.cap ≤ signerTail) :
    Pr{let z ← checkReturned ((fourEntryHolderWideBbs h).run (fun _ => none)) (verifyFramedOutput h ctx bp2 digest pairing)}[z.1 = false] ≤
      h.abortLoss signerTail + bbsAttemptSamplerLoss U N := by
  rw [checkReturned_failure _ _ (fun a cache ha => verifyFramedOutput_on_return h ctx bp2 digest pairing
    reg bounds x adm _ cache a (fourEntryHolderWideBbs_support_subset h _ ha))]
  exact fourEntryHolderWideBbs_abort_le h x adm signerTail hDigest

end DeviceBinding.AcceptedTranscript.G2
