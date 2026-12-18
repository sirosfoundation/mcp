-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyDigit

/-! Exact hit mass for one persistent DATE address, with its previously
stored reply unchanged. This is a fixed nonce experiment. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Trial Table Setup Admissible)

namespace OneDigit

variable (p : Parameters) (scope : ScalarPluginContext)
    (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)
local notation "D" => request scope

private theorem add_uniform {A B : Type} [AddGroup A] [SampleableType A]
    (x : A) (f g : A → ProbComp B) (eq : ∀ i, f i =ᵈ g (i + x)) :
    (($ᵗ A) >>= f) =ᵈ (($ᵗ A) >>= g) :=
  (EvalDistEq.bind_right _ eq).trans (PS.uniform_bind (Equiv.addRight x) g)

theorem move_law (z : Offset) :
    moveDate scope z <$> Honest.draws D =ᵈ Honest.draws D := by
  simp only [Honest.draws,map_bind,map_pure]
  refine add_uniform z.1 _ _ fun rho => ?_
  iterate 5 refine EvalDistEq.bind_right _ fun _ => ?_
  refine add_uniform (dateOffset D z) _ _ fun _ => ?_
  exact EvalDistEq.rfl

theorem mix :
    (do let r ← Honest.draws D; let z ← $ᵗ Offset; pure (moveDate scope z r)) =ᵈ
      Honest.draws D := by
  refine (EvalDistEq.bind_bind_swap _ _ _).trans ?_
  refine EvalDistEq.trans ?_ (EvalDistEq.bind_const ($ᵗ Offset) (Honest.draws D))
  refine EvalDistEq.bind_right _ fun z => ?_
  rw [← map_eq_pure_bind]
  exact move_law scope z

def holderBad (r : Honest.Draw D) : Prop :=
  (w.holder + r.t.shift) • p.holderBase = 0

theorem holder_mass (base : p.holderBase ≠ 0) :
    Pr{let r ← Honest.draws D}[holderBad p scope w r] = Honest.fee := by
  have E : (fun r : Honest.Draw D => r.t.shift) <$> Honest.draws D =ᵈ ($ᵗ BLSScalar) := by
    simp only [Honest.draws,map_bind,map_pure]
    refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
    refine EvalDistEq.trans ?_ (show (($ᵗ BLSScalar) >>= pure) =ᵈ ($ᵗ BLSScalar) by
      rw [bind_pure])
    refine EvalDistEq.bind_right _ fun shift => ?_
    iterate 4 refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
    exact EvalDistEq.bind_const _ _
  have law := E.prEvent_eq (fun t => (w.holder + t) • p.holderBase = 0)
  rw [prEvent_map,Honest.holder_loss p w base] at law
  exact law

theorem factor {A B : Type} (src : ProbComp A) (next : A → ProbComp B)
    (bad : A → Prop) (pass : B → Prop) (eps : ℝ≥0∞)
    (yes : ∀ a, ¬bad a → Pr{let z ← next a}[pass z] = eps)
    (no : ∀ a, bad a → Pr{let z ← next a}[pass z] = 0) :
    Pr{let z ← src >>= next}[pass z] = (1 - Pr{let a ← src}[bad a]) * eps := by
  classical
  rw [← prEvent_not_eq_one_sub,prEvent_bind_eq_tsum,prEvent_eq_tsum_ite src (fun a => ¬bad a),
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  by_cases h : bad a
  · simp [no a h,h]
  · simp [yes a h,h]

variable (c a b : BlsG1) (word : FieldWord) [DecidableEq Address]

local notation "Q" => Honest.queries p D n hash cyclic w
local notation "Cell" => row p scope n hash c a b

def initial : Table := fun j => if j = Cell then some word else none

local notation "T" => initial p scope n hash c a b word

theorem covers : Covers p D n hash T {Cell} := by
  intro _ _ j _ occupied
  rw [Finset.mem_singleton]
  by_contra ne
  simp [initial,ne] at occupied

theorem contact_iff (nz : c ≠ 0) (r : Honest.Draw D) :
    Hit p D n hash cyclic w T r ↔ ¬holderBad p scope w r ∧ Q r 2 = Cell := by
  constructor
  · rintro ⟨keep,i,occupied⟩
    have e : Q r i = Cell := by
      by_contra ne
      simp [initial,ne] at occupied
    have two : i = 2 := (query_tag p D n hash cyclic w r i).symm.trans
      (congrArg roleTag e)
    exact ⟨(of_decide_eq_true keep).1,two ▸ e⟩
  · rintro ⟨hold,e⟩
    have name := names_query p D n hash cyclic w r 2
    rw [e] at name
    have targetName : Names p D n hash c Cell := ⟨_,rfl⟩
    have he := (names_unique p D n hash name targetName).2
    exact ⟨decide_eq_true ⟨hold,ne_of_eq_of_ne he nz⟩,2,by rw [e]; simp [initial]⟩

theorem hit_exact (nz : c ≠ 0) (base : p.holderBase ≠ 0) (bit : w.value.val ≤ 1) :
    Pr{let r ← Honest.draws D}[Hit p D n hash cyclic w T r] =
      (1 - Honest.fee) * ((blsOrder : ℝ≥0∞) ^ 3)⁻¹ := by
  rw [← (mix scope).prEvent_eq]
  refine (factor _ _ (holderBad p scope w) _ (((blsOrder : ℝ≥0∞) ^ 3)⁻¹) ?_ ?_).trans ?_
  · intro r hr
    rw [← map_eq_pure_bind,prEvent_map]
    obtain ⟨z,hz⟩ := target p scope n hash cyclic w c a b bit r
    refine (prEvent_congr _ _ (fun u => u = z) ?_).trans ?_
    · intro u
      rw [contact_iff p scope n hash cyclic w c a b word nz]
      constructor
      · intro same
        have eq : Q (move D u r) 2 = Q (move D z r) 2 := same.2.trans hz.symm
        exact offset_unique p D n hash cyclic w base r u z eq
      · rintro rfl
        exact ⟨hr,hz⟩
    · rw [SampleableType.prEvent_uniformSample_eq_singleton]
      simp only [Offset,Fintype.card_prod,ZMod.card,Nat.cast_mul,pow_succ,pow_zero,one_mul,mul_assoc]
  · intro r hr
    rw [← map_eq_pure_bind,prEvent_map]
    exact prEvent_eq_zero_of_forall_not _ _ fun z h =>
      ((contact_iff p scope n hash cyclic w c a b word nz (moveDate scope z r)).mp h).1 hr
  · rw [holder_mass p scope w base]

end OneDigit

end DeviceBinding.SharpDate.Privacy
