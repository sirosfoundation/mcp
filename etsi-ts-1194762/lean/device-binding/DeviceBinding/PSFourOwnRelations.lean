-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourOwnEmptyCases

/-! # Translate the supplied pair of openings to the standard two-generator experiment -/

namespace DeviceBinding.PSFour.Typed.Six

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open SharedBitLocalPrivacy CanonicalFourSlot

set_option exponentiation.threshold 1024
set_option maxHeartbeats 540000
set_option maxRecDepth 8192

open G1 G2 SharedBitFSPrivacy SharedBitWirePrivacy OracleComp OracleSpec ENNReal
variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    (n : PluginNonce) (r : Fin 6 → BLSScalar)
local notation "pts" => PS.commitments p.pg id (messages d) r
local notation "C" => localDevice (cfg := cfg) request domain pts p.pg 128 32 p.digest n
local notation "W" => deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d) r d

open Star
variable {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
local notation "A" => MixedChallenge Profile.sharedBit 4 cfg.reps cfg.bc
local notation "H" => PSFour.Address GT 6 6 0
local notation "S" => registered p
variable (after : PSDate.Holder 6 RawIssuerMessage → PluginNonce →
    OracleComp (ProverSpec (PSFour.Address GT 6 6 0)
      (MixedChallenge .sharedBit 4 cfg.reps cfg.bc)) (Setup.Packet (registered p)))
local notation "runPrefix" => HolderPorts.issuancePrefix S (rawMessages d) after e base

section Reports
variable {F G : Type} [Field F] [AddCommGroup G] [Module F G]

/-- Difference coefficients, with no choice of openings by the scorer. -/
def relationRows : Option ((F × F) × (F × F)) → List F
  | none => []
  | some (a,b) => [a.1-b.1,a.2-b.2]

theorem relationRows_iff (pg : PedGens G) (r : Option ((F × F) × (F × F))) :
    IsGenRel [pg.Y0,pg.Y1] (relationRows r) ↔
      ∃ a b, r = some (a,b) ∧ PedRel pg a b := by
  rcases r with _|⟨a,b⟩
  · simp [IsGenRel,relationRows]
  constructor
  · rintro ⟨_,⟨v,hv,hne⟩,eq⟩
    refine ⟨a,b,rfl,?_,?_⟩
    · rintro rfl
      simp only [relationRows,sub_self,List.mem_cons,List.not_mem_nil,or_false,or_self] at hv
      exact hne hv
    · simpa only [relationRows,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.sum_cons,List.sum_nil,add_zero] using eq
  · rintro ⟨x,y,h,ne,eq⟩
    cases h
    refine ⟨rfl,?_,?_⟩
    · by_contra hn
      push Not at hn
      exact ne (Prod.ext (sub_eq_zero.mp (hn _ (by simp [relationRows])))
        (sub_eq_zero.mp (hn _ (by simp [relationRows]))))
    · simpa only [relationRows,List.zipWith_cons_cons,List.zipWith_nil_left,
        List.sum_cons,List.sum_nil,add_zero] using eq

theorem measured_relation {Y : Type} (gens : List G) (draw : ProbComp Y)
    (report : Y → List F) :
    adv (relExp gens (report <$> draw)) = Pr{let x ← draw}[IsGenRel gens (report x)] := by
  classical
  unfold adv relExp
  rw [bind_map_left]
  exact Socket.prEvent_bind_pure_congr _ _ _ (fun _ => rfl)

theorem measured_consistency (pg : PedGens G) (r : ProbComp (Option ((F × F) × (F × F)))) :
    Pair.pedAdv pg r = adv (relExp [pg.Y0,pg.Y1] (relationRows <$> r)) := by
  rw [measured_relation]
  apply prEvent_congr_of_support
  exact fun z _ => (relationRows_iff pg z).symm

end Reports

end DeviceBinding.PSFour.Typed.Six
