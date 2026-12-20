-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.ShakeForkParsedRecovery

/-! Separate auxiliary verifier checks at a common statement and announcement.
The assembled tuple below is used only to apply the local extraction lemmas.
No master digest, set of oracle answers or accepting wire presentation is
claimed for the assembled tuple. -/
namespace DeviceBinding

namespace AuxiliaryChecks
variable {profile : Profile} {limbs reps bits : Nat}

def words (original : ChallengeWords profile limbs reps bits)
    (transfer : Fin limbs → ChallengeWords profile limbs reps bits)
    (link sm : ChallengeWords profile limbs reps bits) : ChallengeWords profile limbs reps bits where
  transfer j := (transfer j).transfer j
  onCurve := original.onCurve
  link := link.link
  smBit := sm.smBit
  pa := sm.pa

def responses (original : DeviceResponses limbs reps)
    (transfer : Fin limbs → DeviceResponses limbs reps)
    (link sm : DeviceResponses limbs reps) : DeviceResponses limbs reps where
  transfer j := (transfer j).transfer j
  onCurve := original.onCurve
  link := link.link
  sm := sm.sm

@[simp] theorem pa_words (c : ChallengeWords profile limbs reps bits)
    (tr : Fin limbs → ChallengeWords profile limbs reps bits) (link sm : ChallengeWords profile limbs reps bits)
    (i : SMRound) : paChallenge (words c tr link sm) i = paChallenge sm i := by
  cases profile <;> rfl

variable {G1 Tom : Type} [AddCommGroup G1] [Module BLSScalar G1] [AddCommGroup Tom] [Module TomScalar Tom]
  {order : ∀ Q : P256Point, p256Order • Q = 0} {hash : ByteArray → P256Scalar} {Y0 Y1 : G1} {GT HT : Tom}
  {cfg : TransferConfig} {stmt : PublicStatement G1}
  {first : DeviceAnnouncements G1 Tom stmt.commitments.length cfg.reps}

local notation "Words" => ChallengeWords profile stmt.commitments.length cfg.reps cfg.bc
local notation "Reply" => DeviceResponses stmt.commitments.length cfg.reps

/-- Only the digest of this message occurs in the local verifier checks.
Auxiliary executions may have different hash functions elsewhere. -/
theorem hash_at_message {c : Words} {a : Reply} (other : ByteArray → P256Scalar)
    (same : other stmt.message = hash stmt.message)
    (verified : ParsedDeviceVerify order other Y0 Y1 GT HT cfg stmt first c a) :
    ParsedDeviceVerify order hash Y0 Y1 GT HT cfg stmt first c a := by
  exact { verified with
    messageHashNonzero := same ▸ verified.messageHashNonzero
    linkCheck := by simpa only [same] using verified.linkCheck }

/-- At a common first message, each transfer row can use a separate accepted
transcript. The link can use another transcript. The SM/PA equations come
from the transcript used for that purpose. Keep the original on-curve check. -/
theorem parsed {c link sm : Words} {a l m : Reply}
    {tr : Fin stmt.commitments.length → Words} {t : Fin stmt.commitments.length → Reply}
    (orig : ParsedDeviceVerify order hash Y0 Y1 GT HT cfg stmt first c a)
    (transfers : ∀ j, ParsedDeviceVerify order hash Y0 Y1 GT HT cfg stmt first (tr j) (t j))
    (linked : ParsedDeviceVerify order hash Y0 Y1 GT HT cfg stmt first link l)
    (rounds : ParsedDeviceVerify order hash Y0 Y1 GT HT cfg stmt first sm m) :
    ParsedDeviceVerify order hash Y0 Y1 GT HT cfg stmt first (words c tr link sm) (responses a t l m) := by
  exact { orig with
    transferChecks := fun j i => (transfers j).transferChecks j i
    linkCheck := linked.linkCheck
    smChecks := fun i => by
      dsimp only
      rw [pa_words]
      exact rounds.smChecks i }

/-- The actual public search still uses only the original and the physical
SHAKE response. Auxiliary runs certify the signed limbs, link and chosen PA
round independently. No pair of auxiliary runs has to fork together. -/
theorem search_at_enrollment (pg : Socket.PedGens G1)
    {c replay link sm : Words} {a b l m : Reply}
    {tr : Fin stmt.commitments.length → Words} {t : Fin stmt.commitments.length → Reply}
    (orig : ParsedDeviceVerify p256_order_annihilates hash pg.Y0 pg.Y1 GT HT cfg stmt first c a)
    (physical : ParsedDeviceVerify p256_order_annihilates hash pg.Y0 pg.Y1 GT HT cfg stmt first replay b)
    (transfers : ∀ j, ParsedDeviceVerify p256_order_annihilates hash pg.Y0 pg.Y1 GT HT cfg stmt first (tr j) (t j))
    (linked : ParsedDeviceVerify p256_order_annihilates hash pg.Y0 pg.Y1 GT HT cfg stmt first link l)
    (rounds : ParsedDeviceVerify p256_order_annihilates hash pg.Y0 pg.Y1 GT HT cfg stmt first sm m)
    (diff : ∀ j, ∃ h, c.transfer j h ≠ (tr j).transfer j h)
    (linkDiff : fieldChallenge c.link ≠ fieldChallenge link.link)
    (i : SMRound) (changed : c.smBit i ≠ replay.smBit i)
    (pa : paChallenge c i ≠ paChallenge replay i ∨ paChallenge c i ≠ paChallenge sm i)
    (Q : P256Point) (enrollment : DeviceEnrollment stmt.limbBits Q) (core : DeviceOpenings)
    (opens : List.Forall₂ (Socket.Opens pg) stmt.commitments core)
    (values : core.map (fun op => op.1.val) = enrollment.issuedLimbs) :
    let aux := words c tr link sm
    let cert := responses a t l m
    let forks : TransferForks c aux := diff
    ParsedRecoveryOutcome (stmt := stmt) (cfg := cfg) hash GT HT first c replay aux a b cert forks i Q ∨
      ∃ x y, (x, y) ∈ ((transferFamily forks a cert).map TransferOpenings.blsPair).zip core ∧
        Socket.PedRel pg x y := by
  exact smBitForkSearch_at_enrollment pg orig physical (parsed orig transfers linked rounds)
    diff linkDiff i changed (by simpa only [pa_words] using pa) Q enrollment core opens values

end AuxiliaryChecks
end DeviceBinding
