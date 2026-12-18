-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyDecision
import Socket.Credential.Censor

/-! Any actual query fixes the same fresh blinded commitment. This
includes the original DATE bytes with the digest recomputed from that
point. Count a covered prior cell at most once across the three tags.
An aborted draw never contributes a query. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)

def commitment (rho : BLSScalar) : BlsG1 :=
  w.value • p.pg.Y0 + rho • p.pg.Y1

def Names (c : BlsG1) : Address → Prop
  | .holder f _ | .validity f _ => f.params = p ∧ f.request = d ∧
      f.nonce = n ∧ f.digest = hash p d n c ∧ f.points.commitment = c
  | .date b => ∃ a, d.payload ⟨c,hash p d n c,n⟩ a = b

theorem names_unique {m : PluginNonce} {c c' : BlsG1} {a : Address}
    (h : Names p d n hash c a) (g : Names p d m hash c' a) : n = m ∧ c = c' := by
  cases a with
  | holder | validity =>
    exact ⟨h.2.2.1.symm.trans g.2.2.1,h.2.2.2.2.symm.trans g.2.2.2.2⟩
  | date =>
    obtain ⟨u,hu⟩ := h
    obtain ⟨v,hv⟩ := g
    have e := (d.payload_inj (hu.trans hv.symm)).1
    exact ⟨congrArg DateRangePortStatement.nonce e,congrArg DateRangePortStatement.commitment e⟩

local notation "Q" => Honest.queries p d n hash cyclic w

theorem names_query (r : Honest.Draw d) (i : Fin 3) :
    Names p d n hash (commitment p w r.rho) (Q r i) := by
  fin_cases i
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · exact ⟨_,rfl⟩

theorem same_rho {r t : Honest.Draw d} {i j : Fin 3} (eq : Q r i = Q t j) :
    r.rho = t.rho := by
  have E := names_query p d n hash cyclic w r i
  rw [eq] at E
  have point := (names_unique p d n hash E (names_query p d n hash cyclic w t j)).2
  exact cyclic.injective (add_left_cancel point)

theorem one_blinding (u : BLSScalar) :
    Pr{let r ← Honest.draws d}[r.rho = u] = (blsOrder : ℝ≥0∞)⁻¹ := by
  have law : Honest.Draw.rho <$> Honest.draws d =ᵈ ($ᵗ BLSScalar) := by
    simp only [Honest.draws,map_bind,map_pure]
    refine EvalDistEq.trans ?_ (show (($ᵗ BLSScalar) >>= pure) =ᵈ ($ᵗ BLSScalar) by
      rw [bind_pure])
    refine EvalDistEq.bind_right _ fun rho => ?_
    iterate 5 refine EvalDistEq.trans (EvalDistEq.bind_const _ _) ?_
    exact EvalDistEq.bind_const _ _
  have E := law.prEvent_eq (· = u)
  simpa only [prEvent_map,SampleableType.prEvent_uniformSample_eq_singleton,ZMod.card] using E

theorem one_address (a : Address) :
    Pr{let r ← Honest.draws d}[∃ i, Q r i = a] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases h : ∃ t i, Q t i = a
  · obtain ⟨t,j,hj⟩ := h
    refine (prEvent_mono (Honest.draws d) _ (fun r : Honest.Draw d => r.rho = t.rho) ?_).trans (one_blinding d t.rho).le
    rintro r ⟨i,hi⟩
    exact same_rho p d n hash cyclic w (hi.trans hj.symm)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun t ht => h ⟨t,ht⟩)).trans_le zero_le

variable (start : Honest.Table)

def Occupied (q : Fin 3 → Address) : Prop := ∃ i, (start (q i)).isSome

def Hit (r : Honest.Draw d) : Prop :=
  Honest.keep p w r.t r.rho = true ∧ Occupied start (Q r)

/-- Only existing cells which can name a nonidentity commitment
for this context and digest function need to be covered. -/
def Covers (prior : Finset Address) : Prop :=
  ∀ c, c ≠ 0 → ∀ a, Names p d n hash c a → (start a).isSome → a ∈ prior

theorem hit_le {prior : Finset Address} (h : Covers p d n hash start prior) :
    Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  rw [div_eq_mul_inv]
  refine (prEvent_mono (Honest.draws d) _ (fun r : Honest.Draw d => ∃ a ∈ prior, ∃ i, Q r i = a) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _ (fun a _ => one_address p d n hash cyclic w a))
  rintro r ⟨pass,i,hi⟩
  exact ⟨_,h _ (of_decide_eq_true pass).2 _ (names_query p d n hash cyclic w r i) hi,i,rfl⟩

/-- If several old calls bind the same commitment they need pay for
only one possible value of the fresh blinding. -/
def PointCover (points : Finset BlsG1) : Prop :=
  ∀ c, c ≠ 0 → ∀ a, Names p d n hash c a → (start a).isSome → c ∈ points

theorem points_hit_le {points : Finset BlsG1} (h : PointCover p d n hash start points) :
    Pr{let r ← Honest.draws d}[Hit p d n hash cyclic w start r] ≤
      (points.card : ℝ≥0∞) / blsOrder := by
  have one (c : BlsG1) :
      Pr{let r ← Honest.draws d}[commitment p w r.rho = c] ≤ (blsOrder : ℝ≥0∞)⁻¹ := by
    obtain ⟨u,hu⟩ := cyclic.surjective (c - w.value • p.pg.Y0)
    have E : commitment p w u = c := by
      change u • p.pg.Y1 = _ at hu
      rw [commitment,hu,add_sub_cancel]
    refine (prEvent_mono (Honest.draws d) _ (fun r : Honest.Draw d => r.rho = u) ?_).trans (one_blinding d u).le
    intro r hr
    exact cyclic.injective (add_left_cancel (hr.trans E.symm))
  rw [div_eq_mul_inv]
  refine (prEvent_mono (Honest.draws d) _ (fun r : Honest.Draw d => ∃ c ∈ points, commitment p w r.rho = c) ?_).trans
    (prEvent_exists_finset_le_card_mul _ _ _ (fun c _ => one c))
  rintro r ⟨pass,i,hi⟩
  exact ⟨_,h _ (of_decide_eq_true pass).2 _ (names_query p d n hash cyclic w r i) hi,rfl⟩

end DeviceBinding.SharpDate.Privacy
