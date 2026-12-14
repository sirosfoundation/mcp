-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import G9JointPrior

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open DeviceBinding.PublicRounds Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork AnonymousEnrollment
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8200

open PublicFour.FieldCells
variable {T : Type} {A : T → Type} {b n : ℕ}
    (C : Cover b) (number : Coordinate b ≃ Fin n) (F : Finset ByteArray)
    (msg : (t : T) → A t → Fin 3 → ByteArray)
    (dev : (t : T) → DigestWords → A t → DeviceFrame)
    (P : (t : T) → DigestWords → OracleComp RawSHA (A t))
    (sel : ∀ t u o, Selection C o (dev t u))
    (score : (t : T) → A t → Bool)

local notation "Env" => Occupancy.Environment F
local notation "E(" t ")" => Occupancy.attempt C number (msg t) (dev t) (P t) (sel t) (score t) F
local notation "Trial(" t ")" => Occupancy.after (X := fun _ => Response n (A t)) E(t)
local notation "Tape" => (TableTape F n)
local notation "H(" w ")" => PublicFour.sha C number (extend F (Prod.fst w)) (Prod.snd w)

def schedule (draw : ProbComp T) :
    ProbComp ((t : T) × (_ : Env) × Response n (A t)) :=
  draw >>= fun t => Sigma.mk t <$> Trial(t)

local notation "Game" => schedule C number F msg dev P sel score

/-- Expose all three sampling dimensions of the retained first run.
The order of independent draws can be changed without resampling any
observed SHA, SHAKE or nonce value. -/
theorem first_tape (t : T) :
    (fun z => (z.1.2,z.1.1,z.2.1.1)) <$> Trial(t) =ᵈ
      (do let u ← $ᵗ DigestWords
          let w ← $ᵗ Tape
          pure (u,w)) := by
  let pair := fun (e : Env) (c : Words n) => (e.2,e.1,c)
  have hc : (fun z => (z.1.2,z.1.1,z.2.1.1)) <$> Trial(t) =ᵈ
      (do let e ← $ᵗ Env
          pair e <$> ($ᵗ (Words n) : ProbComp _)) := by
    unfold Occupancy.after
    rw [map_bind]
    apply _root_.EvalDistEq.bind_right
    intro e
    have m := (search_marginal (simulateQ (route C number (extend F e.1)) (P t e.2))
      (score t) (pick C number (extend F e.1) (msg t) (dev t e.2) (sel t e.2 _))).map
        (fun z => pair e z.1)
    simpa only [Occupancy.attempt,joint,Functor.map_map,pair,Function.comp_def] using m
  refine hc.trans ?_
  rw [SampleableType.uniformSample_prod_eq_bind,bind_assoc]
  have swap := OracleComp.EvalDistEq.bind_bind_swap ($ᵗ (↥F → BindingDigest) : ProbComp _)
    ($ᵗ DigestWords) (fun x u => pair (x,u) <$> ($ᵗ (Words n) : ProbComp _))
  simp only [bind_assoc,pure_bind]
  refine swap.trans ?_
  apply _root_.EvalDistEq.bind_right
  intro u
  rw [SampleableType.uniformSample_prod_eq_bind]
  simp only [bind_pure_comp,map_bind,Functor.map_map,pair]
  exact EvalDistEq.rfl

theorem schedule_prior (draw : ProbComp T) (hit : T → DigestWords → PublicSHA → Prop)
    (ε : ℝ≥0∞)
    (hb : ∀ u, Pr{let z ← (do let t ← draw
                              let w ← $ᵗ Tape
                              pure (t,w))}[hit z.1 u H(z.2)] ≤ ε) :
    Pr{let z ← Game draw}[hit z.1 z.2.1.2
      (PublicFour.sha C number (extend F z.2.1.1) z.2.2.1.1)] ≤ ε := by
  let pair := fun (t : T) (u : DigestWords) => do
    let w ← ($ᵗ Tape : ProbComp _)
    pure (t,u,w)
  let bad := fun z : T × DigestWords × Tape => hit z.1 z.2.1 H(z.2.2)
  have law : (fun z => (z.1,z.2.1.2,z.2.1.1,z.2.2.1.1)) <$> Game draw =ᵈ
      (do let t ← draw
          let u ← $ᵗ DigestWords
          pair t u) := by
    unfold schedule
    rw [map_bind]
    apply _root_.EvalDistEq.bind_right
    intro t
    have m := (first_tape C number F msg dev P sel score t).map (fun z => (t,z))
    simpa only [Functor.map_map,Function.comp_def,pair,map_bind,map_pure] using m
  have same := (law.trans (OracleComp.EvalDistEq.bind_bind_swap draw ($ᵗ DigestWords) pair)).prEvent_eq bad
  rw [prEvent_map] at same
  refine same.trans_le ?_
  apply prEvent_bind_le_of_forall_le
  intro u
  have e := hb u
  simp only [pair,bind_pure_comp] at e ⊢
  have law' := (show (draw >>= fun t => (fun w : Tape => (t,u,w)) <$> ($ᵗ Tape : ProbComp _)) =
      (fun z : T × Tape => (z.1,u,z.2)) <$> (draw >>= fun t => (fun w => (t,w)) <$> ($ᵗ Tape : ProbComp _))
        by simp only [map_bind,Functor.map_map])
  rw [law',prEvent_map]
  exact e

local notation "Outside(" e ")" => extend F (Prod.fst e)
local notation "Table(" e "," z ")" => PublicFour.sha C number Outside(e) (Prod.fst (Prod.fst z))
local notation "Cfg(" cfg "," e ")" => DeviceConfig.mk
  (joinedShake (DeviceConfig.shake cfg) (Prod.snd e)) (DeviceConfig.profile cfg)
  (DeviceConfig.limbs cfg) (DeviceConfig.reps cfg) (DeviceConfig.bits cfg) (DeviceConfig.fits cfg)
local notation "Partner(" t "," e "," z "," cfg ")" =>
  Partners C number Outside(e) (msg t) (dev t (Prod.snd e))
    (P t (Prod.snd e)) (score t) Cfg(cfg,e) z

theorem schedule_priced (cfg : DeviceConfig) (bits : cfg.bits ≤ 256)
    (size : cfg.limbs * cfg.reps ≤ 65536) (entropy : 128 ≤ cfg.bits * cfg.reps)
    (covers : ∀ t, Occupancy.recoveryKeys C number (msg t) (dev t) (P t) cfg ⊆ F)
    (registered : ∀ t u a, Alias.Registered (dev t u a).tail)
    (q : ℕ) (budget : ∀ t u, IsQueryBoundP (P t u) (fun _ => True) q)
    (draw : ProbComp T) (hit : T → DigestWords → PublicSHA → Prop)
    (ε : ℝ≥0∞)
    (hb : ∀ u, Pr{let z ← (do let t ← draw
                              let w ← $ᵗ Tape
                              pure (t,w))}[hit z.1 u H(z.2)] ≤ ε)
    (ok : (t : T) → Env → Response n (A t) → Prop)
    (obtainable : ∀ t e z, score t z.1.2.1 = true →
      ¬ hit t e.2 Table(e,z) → Partner(t,e,z,cfg) → ok t e z)
    (scalarCut aliasCut : ℕ) :
    Pr{let x ← Game draw}[score x.1 x.2.2.1.2.1 = true ∧ ¬ ok x.1 x.2.1 x.2.2] ≤
      Occupancy.physicalLoss cfg q scalarCut aliasCut + ε := by
  let fail := fun t (e : Env) z => score t z.1.2.1 = true ∧ ¬ Partner(t,e,z,cfg)
  refine (prEvent_mono _ _ (fun x => fail x.1 x.2.1 x.2.2 ∨ hit x.1 x.2.1.2 Table(x.2.1,x.2.2)) ?_).trans
    ((prEvent_or_le ..).trans (add_le_add ?_ (schedule_prior C number F msg dev P sel score draw hit ε hb)))
  · intro x rejected
    by_cases h : hit x.1 x.2.1.2 Table(x.2.1,x.2.2)
    · exact .inr h
    exact .inl ⟨rejected.1,fun k => rejected.2 (obtainable _ _ _ rejected.1 h k)⟩
  unfold schedule
  apply prEvent_bind_le_of_forall_le
  intro t
  rw [prEvent_map]
  apply Occupancy.priced C number (msg t) (dev t) (P t) (sel t) (score t) F
    cfg bits size entropy (covers t) (registered t) q (budget t) (fail t)
  intro e good
  let roles := Cfg(cfg,e)
  have bound := four_failure_le C number Outside(e) (msg t) (dev t e.2)
    (sel t e.2 _) (P t e.2) (score t) roles (Occupancy.limit cfg 528) (budget t e.2)
  have zero : Pr{let z ← E(t) e}[score t z.1.2.1 = true ∧
      Heavy C number Outside(e) (dev t e.2) roles (Occupancy.limit cfg 528) z] = 0 :=
    (prEvent_eq_zero_iff _ _).mpr (fun z _ h => good.not_heavy C number (dev t e.2) cfg.shake z h.2)
  exact bound.trans ((add_le_add le_rfl zero.le).trans (add_zero _).le)


end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
