-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.MixedExtraction
import DeviceBinding.MixedRates
import DeviceBinding.MixedStar
import DeviceBinding.PrimeOrders

/-! # Joint extraction from the native four-slot ideal acceptance game

The adversary queries three tagged scalar interfaces and one device interface
through a shared native key space. The translator spends four additional
queries decorating the base output. The compact verifier reads the same four
addresses from the cache. Both expenditures are included in the conservative
syntactic query bound. The conclusion preserves the original output, including
the proof in each pair, and counts all replay runs.

Instantiation still needs the actual compact statement/first-message encoding,
native acceptance correspondence, core and plugin soundness, and wiring into
the credential. The theorem compares ideal interface games. -/

open OracleComp OracleSpec ENNReal
namespace DeviceBinding
open Star Socket

set_option exponentiation.threshold 384

/-- Identify the three scalar DSTs and the one device role. Device addresses
can carry the logical (pre-hash) source without being globally byte-injective. -/
def mixedAddressRole {DeviceKey : Type} : ((ByteArray × ByteArray) ⊕ DeviceKey) → PresentationHashAddress
  | .inl (dst, payload) => .hashToScalar dst payload
  | .inr _ => .sha256 ByteArray.empty

variable {DeviceKey Out : Type} [DecidableEq DeviceKey]
    {profile : Profile} {limbs reps bits : Nat}

local notation "A" => MixedChallenge profile limbs reps bits
local notation "D" => DeviceAnswer profile limbs reps bits
local notation "Key" => ((ByteArray × ByteArray) ⊕ DeviceKey)
local notation "Output" => (Out × (Fin 4 → A))

/-- The probability on the left is computed using the adaptive native prover and its
native acceptance predicate. The extractor runs the query-accounted decorated prover. -/
theorem nativeFourSlotJoint {G : Type} [AddCommGroup G] [Module BLSScalar G] {L : Nat}
    {Stmt Proof Commit : Fin 4 → Type} {I : Issuer BLSScalar G L}
    [DecidableEq A] [Inhabited A]
    (S : StarSetting 4 Stmt Proof Commit Key A Output) (X : PairSocket BLSScalar G L 3 S I)
    (key : Fin 4 → Out → Key) (payload : Fin 4 → Out → ByteArray)
    (hkey : ∀ i z, S.hashOf i z = key i z.1)
    (hrole : ∀ i o, mixedAddressRole (key i o) = mixedAddress i (payload i o))
    (hslot : X.slot = fourSlot profile limbs reps bits)
    (hcore : X.CoreSound) (hplug : X.PlugSound) (hwired : X.Wired)
    (k : I.K) (W : Out → Prop)
    (nativeWin : Out → (Fin 4 → Nat ⊕ D) → Bool)
    (haccept : ∀ o a, (restrictS S (fun z => W z.1 ∧ X.pkOf (S.stmt 0 z) = I.pk k)).accepts (o,a) a =
        nativeWin o (fun i => mixedReply (key i o) (a i)))
    (P : OracleComp (NativeMixedSpec (ByteArray × ByteArray) DeviceKey D) Out)
    (q : Nat) (hq : IsQueryBoundP P (fun t => isNativeMixedQuery t = true) q) :
    let native := (fun z => nativeWin z.1 z.2) <$>
      (Prod.fst <$> (simulateQ nativeMixedImpl (scanNativeMixed key P)).run
        ((fun _ => none), (fun _ => none)))
    let experiment := FirstAccepting.extract S X.slot (q + 4) (decorateMixed key P)
    (Pr{let b ← native}[b = true] -
      (((q + 4 + 4) * fourEll profile limbs reps bits : Nat) : ℝ≥0∞) / Fintype.card A ≤
      Pr{let z ← experiment}[∃ o π₂, z.1 = some (o, π₂) ∧ S.ok o = true ∧ W o.1 ∧
        X.pkOf (S.stmt 0 o) = I.pk k ∧ CompatPairs S X.slot o π₂ ∧ X.JointConclusion k o π₂]) ∧
      expRuns experiment ≤ 1 + ((q + 4 + 4 : Nat) : ℝ≥0∞) := by
  let : UniformAnswerMeasure ((Unit →ₒ A) : OracleSpec _) := UniformAnswerMeasure.ofFiniteNonempty _
  let win := fun z : Output => W z.1 ∧ X.pkOf (S.stmt 0 z) = I.pk k
  have hm : HashMult S 1 := by
    intro addr
    apply (Set.ncard_le_one).mpr
    rintro i ⟨o, hi⟩ j ⟨o', hj⟩
    apply mixedAddress_identifies_slot i j (payload i o.1) (payload j o'.1)
    rw [← hrole, ← hrole, ← hkey i o, ← hkey j o', hi, hj]
  have hb : ∀ i, (X.slot i).Bound ∧ (X.slot i).ell ≤ fourEll profile limbs reps bits := by
    rw [hslot]
    exact fourSlotBounds profile limbs reps bits
  have hq' := decorateMixed_queryBound key P q hq
  obtain ⟨hs, hc⟩ := FirstAccepting.firstAcceptingPair S X.slot 1 _ hm hb (q+4)
    (decorateMixed key P) ((isQueryBoundP_congr_pred fun t => by cases t <;> simp).mp hq') win
  have he := starVerifyRun_decorated_native (restrictS S win) key P nativeWin hkey haccept
  rw [he.prEvent_eq] at hs
  simp only [Nat.cast_one, one_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hs hc ⊢
  refine ⟨hs.trans (prEvent_mono _ _ _ ?_), hc⟩
  rintro z ⟨o, π₂, hz, ho, hw, hp⟩
  exact ⟨o, π₂, hz, ho, hw.1, hw.2, hp, jointMeaning X hcore hplug hwired k o π₂ ho hw.2 hp⟩

end DeviceBinding
