-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSDatePmSound
import Socket.Credential.OnlinePublic

/-! # Three-entry retained recovery with a randomized PS issuer

Use a fresh nonzero group element for every forwarded issuance
request. The key is sampled once, issuance closes, then the nonce
is sampled. One success record must explain the public disclosures,
the PS authentication, the interval and the public polynomial pseudonym.
The costs count complete second-stage runs of the typed prover,
including the first. The game reductions retain their own advantages.
No encoding of the PS query or security of PS is claimed. -/

namespace DeviceBinding.PSDatePm.Config

open Star Socket Socket.Credential AcceptedTranscript OracleComp OracleSpec ENNReal

set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

variable {L N D k : ℕ} {Msg : Type} (C : Config L N D k Msg)
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0})

local notation "X" => C.pair e

abbrev Saved (Nonce : Type) :=
  (PS.Secret BLSScalar L × List (Fin L → Msg) × Nonce ×
    Family.Decorated 2 (Packet L N D k Msg) × (Fin 3 → FieldWord)) ×
    ExtOut (Family.Decorated 2 (Packet L N D k Msg)) C.family.Proofs

variable {Nonce : Type} (encode : Nonce → Octets)
local notation "B" => (C.binds encode)
local notation "R" => C.relation e
local notation "J" => C.toConfig.signer e base

/-- State the interval, ordered polynomial and successful record on the actual vector,
retaining the equality of all the components with the returned values. -/
def Recovered (z : C.Saved Nonce) : Prop :=
  let o := z.1.2.2.2.1
  let k := z.1.1
  let log := z.1.2.1
  (X).PublicExplanation R z ∧
  o.1.issuer = PS.publicKey C.base k ∧ o.1.nonce.val = encode z.1.2.2.1 ∧
  ∃ (M : Fin L → Msg) (w : (X).frame.CompositeWitness),
    (X).witnessReading z.2 = some w ∧ M ∈ log ∧ C.admits M ∧
    (X).frame.scan log w.core.values = some M ∧ w.core.values = C.encode ∘ M ∧
    (∀ i, M (C.rev i) = o.1.disclosed i) ∧
    PS.verify e C.base (PS.publicKey C.base k) (C.encode ∘ M) w.core.witness ∧
    C.date.lo ≤ (C.encode (M (C.pos C.date.position))).val ∧
    (C.encode (M (C.pos C.date.position))).val ≤ C.date.hi ∧
    C.polynomial (C.encode ∘ M) = o.1.nym

theorem decoded {z : C.Saved Nonce}
    (acc : (X).Accepted B z.1) (ok : (X).PublicExplanation R z) :
    C.Recovered e encode z := by
  have issued : z.1.2.2.2.1.1.issuer = PS.publicKey C.base z.1.1 := acc.2.1
  refine ⟨ok,issued,(C.nonce e encode _ _).mp acc.2.2,?_⟩
  obtain ⟨_,w,M,_,read,_,holds,scan,mem,adm,encoded,raw⟩ := ok
  have sig := C.signedPredicates e _ w holds
  change w.core.values = C.encode ∘ M at encoded
  rw [issued,encoded] at sig
  refine ⟨M,w,read,mem,adm,scan,encoded,?_,sig⟩
  intro i
  exact raw _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

variable [DecidableEq (Address GT L N D)] [Fintype Nonce] [SampleableType Nonce]
  [Inhabited Msg] [DecidableEq Msg]
  (A : UnfAdv (Address GT L N D) FieldWord BlsG1 BlsG1 Msg Nonce
    (Family.Decorated 2 (Packet L N D k Msg)) (PS.Public BlsG2 L) L)
  (q₁ q₂ : ℕ)

theorem recovery (s : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (X).onlineRetained J A q₂ =ᵈ (X).onlineOriginal J A) ∧
    Pr{let z ← (X).onlineRetained J A q₂}[(X).Accepted B z.1.1 ∧ ¬ C.Recovered e encode z.1] ≤
      (3 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord + (X).onlineScans J A q₂ ∧
    expRuns ((X).onlineRetained J A q₂) ≤ (q₂ : ℝ≥0∞) + 4 := by
  have law := (X).onlineJointPublic J A q₂ s hs R (C.implements e)
    (C.shape e) B (fun _ => 1) (C.oneNonce encode inj)
    (C.mult e) (ℓ := BbsDate.ell) (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩)
    (C.sound e) q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law.1,?_,?_⟩
  · refine (prEvent_mono _ _ _ (fun z h =>
      ⟨h.1,fun ok => h.2 (C.decoded e encode h.1 ok)⟩)).trans (law.2.1.trans (le_of_eq ?_))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num [mul_comm (q₁ : ℝ≥0∞)]
  · exact law.2.2.trans (le_of_eq (by push_cast; ring))


/- The only PS issuer advantage is ordinary forgery on an unsigned
vector. There is no exceptional PS failure output to charge. -/
omit [DecidableEq (Address GT L N D)] [Fintype Nonce] [SampleableType Nonce]
    [Inhabited Msg] [DecidableEq Msg] in
theorem noFailure
    (attack : PS.Public BlsG2 L →
      OracleComp (unifSpec + Issuance.Send BLSScalar BlsG1 BlsG1 L) (Option Empty)) :
    Pair.onlineFail J attack = 0 := by
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro _ _ ⟨b,_⟩
  exact Empty.elim b

/- Both reductions forward at most the pre-nonce issuance budget.
Stopping replay cannot introduce additional issuer calls. -/
omit [Fintype Nonce] [Inhabited Msg] [DecidableEq Msg] in
theorem issuer_calls (s cap : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (pk : PS.Public BlsG2 L) :
    IsQueryBoundP ((X).forger A q₂ pk) (fun q => q.isRight = true) s ∧
    IsQueryBoundP ((X).limitedMap A q₂ cap (X).authOut pk) (fun q => q.isRight = true) s :=
  ⟨((X).issuer_calls A q₂ s hs pk).1,(X).limitedMap_calls A q₂ cap (X).authOut pk s (hs pk)⟩

/-- A cap of n additional passes retains the original law and pays
the one tail allowance for the extractor and its bounded clients. -/
theorem capped (s n : ℕ)
    (hs : ∀ pk, IsQueryBoundP (A.phase1 pk) (fun q => q.isRight = true) s)
    (inj : Function.Injective encode)
    (hq₁ : ∀ pk, IsQueryBoundP (A.phase1 pk) (· matches .inl (.inr _)) q₁)
    (hq₂ : ∀ st n, IsQueryBoundP (A.phase2 st n) (· matches .inr _) q₂) :
    ((fun z => z.1.1) <$> (X).onlineCapped J A q₂ n =ᵈ (X).onlineOriginal J A) ∧
    Pr{let z ← (X).onlineCapped J A q₂ n}[(X).Accepted B z.1.1 ∧ ¬ C.Recovered e encode z.1] ≤
      (3 * q₁ : ℝ≥0∞) / Fintype.card Nonce +
        ((q₂ + 3) * BbsDate.ell : ℝ≥0∞) / Fintype.card FieldWord +
        ((X).onlineLimitedScans J A q₂ (n+1) + ((q₂ : ℝ≥0∞) + 4) / ((n+1 : ℕ) : ℝ≥0∞)) ∧
    (∀ z ∈ support ((X).onlineCapped J A q₂ n), z.2 ≤ n+1) := by
  have law := (X).onlineCappedScans J A q₂ s hs n R (C.implements e)
    (C.shape e) B (fun _ => 1) (C.oneNonce encode inj)
    (C.mult e) (ℓ := BbsDate.ell) (fun _ => ⟨BbsDate.slot_bound,le_rfl⟩)
    (C.sound e) q₁
    (fun pk => (isQueryBoundP_congr_pred fun t => by rcases t with (_ | _) | _ <;> rfl).mp (hq₁ pk))
    (fun st n => (isQueryBoundP_congr_pred fun t => by cases t <;> rfl).mp (hq₂ st n))
  refine ⟨law.1,?_,law.2.2⟩
  refine (prEvent_mono _ _ _ (fun z h =>
    ⟨h.1,fun ok => h.2 (C.decoded e encode h.1 ok)⟩)).trans (law.2.1.trans (le_of_eq ?_))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num [mul_comm (q₁ : ℝ≥0∞)]
  rw [show (1 : ℝ≥0∞) + (q₂ + 3) = q₂ + 4 by ring]

end DeviceBinding.PSDatePm.Config
