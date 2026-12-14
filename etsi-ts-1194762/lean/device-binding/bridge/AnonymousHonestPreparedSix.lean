-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import AnonymousHonestFourBound
import HonestFourMessageInj
import HonestFourSaltTail
import HonestFourSixBudget

namespace DeviceBinding.AcceptedTranscript.G2
open AnonymousEnrollment.Search.Runtime AnonymousEnrollment.Search.Runtime.HonestSource AnonymousEnrollment SharedShaReplay.AuxiliaryCommon
open G9 CanonicalFourSlot Socket OracleComp OracleSpec G1 SharedShaReplay SharedShaXmd
set_option exponentiation.threshold 1024
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

variable {L k : Nat} {cfg : TransferConfig}
variable (h : FourEntryHolderConfig L 6 6 k TomPoint cfg)
variable {base : BbsEphRequest h.deviceContext.stmt.commitments.length 6 L}
variable (ctx : RegisteredFrameContext (holderVerifierBase cfg base) h.dateCfg h.pseudonymCfg)
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq GT]
variable (bp : BlsG2) (digest : ByteArray → BindingDigest)
variable (pairing : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
variable (fits : cfg.bc ≤ 384)
local notation "B" => holderVerifierBase cfg base
variable {K : Type} (keyGen : ProbComp K) (key : K → ConfiguredBbsSigningKey ((holderVerifierBase cfg base).issuerSetup bp))
variable (sign : K → (Fin L → BLSScalar) → Option (BlsG1 × BLSScalar))
variable (issuer : ConfiguredBbsPublicKey ((holderVerifierBase cfg base).issuerSetup bp)) (point : issuer.point = base.issuer)
variable (nondegenerate : ∀ x : BlsG1, pairing x bp = 0 → x = 0)


variable (req : ByteArray → AnnexPresentationRequest)

open SharedShaReplay.AuxiliaryTransfer BbsMarginal ENNReal
open scoped Classical
noncomputable section
local notation "Count" => h.deviceContext.stmt.commitments.length
variable (keys : Finset ByteArray)
local notation "Draw" => BbsWorldDraw Count cfg.reps keys
variable (init : SharedShaXmd.Cache)
variable (G : BbsWorldDraw h.deviceContext.stmt.commitments.length cfg.reps keys → ByteArray → Prefix128)
local notation "D" => (h.issued.core.points h.request.pedersen)
local notation "H" => extendSHA h keys init

open FourWalletRetry

local notation "Bad" => (fun a out => failed h ctx bp (H a) pairing (G a) fits keyGen key sign issuer point nondegenerate req out)
/-- After registration and preparation of all six hidden openings,
sample one physical SHA extension. Count all wallet aborts and actual
retained-reader rejection. This does not price preparation itself. -/
theorem honest_prepared_six (reg : HolderRegistration h ctx bp digest)
    (sch : init (registeredSchemaAddress base.scope.issuerSchema) =
      some (digest (registeredSchemaAddress base.scope.issuerSchema)))
    (env : init (bytes (ctx.envelope D)) = some (digest (bytes (ctx.envelope D))))
    (hidden : ctx.disclosedBytes = []) (blank : ctx.disclosed = [])
    (good : (config ctx).check = true) (request : req ctx.request.nonce = ctx.request)
    (tc : cfg = ⟨128,2,112,8⟩) (count : Count = 4)
    (sets : h.deviceContext.sets = 32) (cap : h.deviceContext.cap = 128)
    (prior : Finset ByteArray) (limit : prior.card ≤ 2^254)
    (fresh : ∀ b, b ∉ prior → init b = none)
    (messages : ∀ r s, msgAt h r s ∈ keys)
    (free : HonestPrefix.Free init)
    (cover : ∀ c, AllQueriesSatisfy (HonestXmd.tripleRead (firstPayload h c) bbsTag) (· ∈ keys))
    (x : BLSScalar) (ad : h.Admitted x) :
    Pr{let z ← trial h fits keys init G (base := base)}[Bad z.1 z.2.1] ≤
      24 * (2^128 : ℝ≥0∞)⁻¹ + 1 / 2^256 := by
  have cells : Count * cfg.reps ≤ 65536 := by rw [count,tc]; decide
  have inj : ∀ r, Function.Injective (msgAt h r) := by
    intro r
    exact LiveSalt.unique ctx D _ _ (reg.deviceMessage _)
  have tail := tail_rare h keys init cells (by omega) cap prior limit fresh inj messages
  exact (physical_failure_le h ctx bp digest pairing fits keyGen key sign issuer point
    nondegenerate req keys init G reg sch env hidden blank good request cells free cover x ad
    signerTail).trans ((add_le_add (add_le_add le_rfl tail) le_rfl).trans
      (physical_six_budget h tc count sets))

end
end DeviceBinding.AcceptedTranscript.G2
