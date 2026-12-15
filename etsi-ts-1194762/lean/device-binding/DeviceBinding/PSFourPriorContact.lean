-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPriorDevice
import DeviceBinding.PSDatePmDirectPrior

/-! # Classify new scalar and device cells in the complete unfiltered wallet -/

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
open PriorReplay
variable (old : Cache (PSFour.Address GT 6 6 0) (Reply 4))

private theorem new_cell {K V : Type} [DecidableEq K] [SampleableType V] {m : ℕ}
    (q : Fin m → K) (c : Cache K V) {z : (Fin m → V) × Cache K V}
    (hz : z ∈ support ((simulateQ roImpl (WordReader.collect q)).run c))
    (k : K) (hk : (z.2 k).isSome) :
    (c k).isSome ∨ ∃ i, k = q i := by
  induction m generalizing c with
  | zero =>
    simp only [WordReader.collect,seqFin,simulateQ_pure,StateT.run_pure,
      support_pure,Set.mem_singleton_iff] at hz
    subst z
    exact Or.inl hk
  | succ m ih =>
    rw [WordReader.steps] at hz
    simp only [seqFin,StateT.run_bind,mem_support_bind_iff,StateT.run_pure,
      support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := hz
    rw [← WordReader.steps (fun i : Fin m => q i.succ)] at hy
    rcases ih (fun i => q i.succ) x.2 hy hk with h | ⟨i,hi⟩
    · exact (Socket.roStep_support _ _ _ hx k h).elim
        (fun a => Or.inr ⟨0,a⟩) Or.inl
    · exact Or.inr ⟨i.succ,hi⟩

local notation "C₃" => scalar p
variable (w : PSDate.Holder 6 RawIssuerMessage) (t : (scalar p).Tape)
    (record : w.record = rawMessages d)
local notation "points" => PS.commitments p.pg id (messages d) t.two.opening
local notation "tag" => PSDatePm.Config.onTape (scalar p) w (hashVector p) t
local notation "q" => PSDatePm.Config.queries (scalar p) e w n tag t (Provision.cyclic p)

def ScalarTouch : Prop := ∃ i, (old (Setup.translate (q i))).isSome

include record in
/-- On release, the fourth verifier address is already present in the
device cache. Only the three translated scalar addresses can be new. -/
theorem after_contact (z : Attempt p d n t.two.opening)
    (hz : z ∈ support (device p d n t.two.opening))
    (y : WalletResult p GT)
    (hy : y ∈ support ((simulateQ roImpl (afterDevice p n e w t points z.view)).run
      (deviceTable p d n t.two.opening z)))
    (hit : Touches old y.2) :
    Touches old (deviceTable p d n t.two.opening z) ∨ ScalarTouch p n e old w t := by
  unfold afterDevice at hy
  by_cases ha : aborts z.view
  · rw [read_aborted p d n t.two.opening z ha] at hy
    simp only [simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff] at hy
    subst y
    exact Or.inl hit
  obtain ⟨U,salt,K,tr,body,xs,h,hx⟩ := view_eq_of_not_aborts ha
  obtain ⟨v,hv,ok⟩ := supplied (cfg := cfg) request domain
    (PS.commitments p.pg id (messages d) t.two.opening) salt p.pg 128 32 p.digest n
    fits (deviceWitness (cfg := cfg) request domain p.pg 128 32 p.digest n (messages d)
      t.two.opening d) (admitsDevice p d n t.two.opening) (fun _ => none)
    (Or.inr (Or.inr rfl)) validTransfer rfl hz h hx
  simp only [hv,lastFour,simulateQ_map,StateT.run_map,support_map,Set.mem_image,
    simulateQ_bind,StateT.run_bind,mem_support_bind_iff,simulateQ_pure,StateT.run_pure,
    support_pure,Set.mem_singleton_iff] at hy
  obtain ⟨_,⟨a,reads,rfl⟩,rfl⟩ := hy
  obtain ⟨k,seen,present⟩ := hit
  let keys := (S).walletQueries e w n t p.cyclic v.msg v.head
  rcases new_cell keys _ reads k present with oldCell | ⟨i,rfl⟩
  · exact Or.inl ⟨k,seen,oldCell⟩
  induction i using Fin.lastCases with
  | last =>
    obtain ⟨b,cell,_⟩ := ok.2.2.2.2.2
    refine Or.inl ⟨_,seen,?_⟩
    simp only [keys,Setup.walletQueries,Fin.lastCases_last]
    exact Option.isSome_iff_exists.mpr ⟨b,cell⟩
  | cast i =>
    have addr := (scalar_inputs p d n e w record t _ K _ v ok a.1).1 i
    exact Or.inr ⟨i,addr ▸ seen⟩

variable (direct : Bool)
include record in
theorem attempt_contact (safe : ¬ ScalarTouch p n e old w t) (known : List P256Point)
    (cover : PointCover old known) :
    Pr{let z ← (simulateQ roImpl (typedAttempt p d n e w t)).run (fun _ => none)}[
      Touches old z.2] ≤ deviceContact known := by
  unfold typedAttempt
  split
  · simp only [launch,simulateQ_bind,StateT.run_bind,deviceCall_empty,bind_map_left]
    refine (prEvent_bind_le_prEvent_of_support _ _
      (fun z => Touches old (deviceTable p d n t.two.opening z)) _ ?_).trans
        (touches_device p d n t.two.opening old known cover)
    intro z hz no
    refine prEvent_eq_zero_of_forall_mem_support _ _ (fun y hy hit => ?_)
    exact (after_contact p d n e old w t record z hz y hy hit).elim no safe
  · simp [simulateQ_pure,StateT.run_pure,Touches]


/-- Cover all digests at this nonce before drawing the opening tape. -/
def ScalarCover (prior : Finset H) : Prop :=
  ∀ x digest, (C₃).InScope n digest x → (old (Setup.translate x)).isSome →
    Setup.translate x ∈ prior

local notation "queryAt" => fun u => PSDatePm.Config.queries (scalar p) e w n
  (PSDatePm.Config.onTape (scalar p) w (hashVector p) u) u (Provision.cyclic p)

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem scalar_cell (cell : H) :
    Pr{let u ← tapes p direct}[∃ i, Setup.translate ((queryAt) u i) = cell] ≤
      (blsOrder : ℝ≥0∞)⁻¹ := by
  by_cases hit : ∃ t i, Setup.translate ((queryAt) t i) = cell
  · obtain ⟨u,i',hu⟩ := hit
    let a := (C₃).coordinate 0 i'
    refine (prEvent_mono _ _ (fun t => t.two.opening a = u.two.opening a) ?_).trans ?_
    · rintro t ⟨i,hi⟩
      have eq := Setup.translate_injective (hi.trans hu.symm)
      dsimp only at eq
      have found := (C₃).query_inScope e w n ((C₃).onTape w (hashVector p) t) p.cyclic t i
      rw [eq] at found
      have same := ((C₃).scope_unique found ((C₃).query_inScope e w n _ p.cyclic u i')).2
      rw [same] at eq
      exact (C₃).query_opening e w n _ p.cyclic 0 eq
    · cases direct with
      | false => exact (C₃).one_blinding a _
      | true =>
        have E := ((C₃).same_openings le_rfl).prEvent_eq (fun op => op a = u.two.opening a)
        simp only [prEvent_map] at E
        exact E.trans_le ((C₃).one_blinding _ _)
  exact (prEvent_eq_zero_of_forall_not _ _ (fun t ht => hit ⟨t,ht⟩)).trans_le zero_le

omit [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem touches_scalar (prior : Finset H) (cover : ScalarCover p n old prior) :
    Pr{let t ← tapes p direct}[ScalarTouch p n e old w t] ≤
      (prior.card : ℝ≥0∞) / blsOrder := by
  rw [div_eq_mul_inv]
  refine (prEvent_mono _ _ (fun t => ∃ x ∈ prior, ∃ i, Setup.translate ((queryAt) t i) = x)
    ?_).trans (prEvent_exists_finset_le_card_mul _ _ _
      (fun x _ => scalar_cell p n e w direct x))
  rintro t ⟨i,hi⟩
  exact ⟨_,cover _ _ ((C₃).query_inScope e w n _ p.cyclic t i) hi,i,rfl⟩

include record in
theorem phase_contact (prior : Finset H) (known : List P256Point)
    (scalarCover : ScalarCover p n old prior) (pointCover : PointCover old known) :
    Pr{let z ← (simulateQ roImpl (phase p d n e w direct)).run (fun _ => none)}[
      Touches old z.2] ≤ (prior.card : ℝ≥0∞) / blsOrder + deviceContact known := by
  rw [phase,simulateQ_bind,StateT.run_bind,roImpl_liftComp,bind_map_left]
  refine (prEvent_bind_le_prEvent_add_of_support _ _
    (ScalarTouch p n e old w) _ (ε := deviceContact known) ?_).trans
    (add_le_add (touches_scalar p n e old w direct prior scalarCover) le_rfl)
  exact fun t _ h => attempt_contact p d n e old w t record h known pointCover

end DeviceBinding.PSFour.Typed.Six
