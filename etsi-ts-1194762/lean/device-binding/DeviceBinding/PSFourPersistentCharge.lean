-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPersistentRepeat
import Socket.Credential.AverageVariation

/-! # Charge each actual, visible pre-call cache on the real path -/

namespace DeviceBinding.PSFour.Typed.Six.Persistent

open Socket Socket.Credential AcceptedTranscript AcceptedTranscript.FourWallet
open CanonicalFourSlot
open OracleComp OracleSpec ENNReal Session MeasureTheory OracleObservation

set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : Provision) (d : {s : P256Scalar // s ≠ 0})
    {GT : Type} [AddCommGroup GT] [Module BLSScalar GT]
    (e : BlsG1 →ₗ[BLSScalar] BlsG2 →ₗ[BLSScalar] GT)
    (base : {b : BlsG1 // b ≠ 0}) [DecidableEq (PSFour.Address GT 6 6 0)]
    (gen : Function.Surjective fun a : BLSScalar => a • base.val)
    (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ) {State : Type}

local notation "H" => PSFour.Address GT 6 6 0
local notation "Table" => Cache H (Reply 4)
local notation "Y" => Option (ReadPacket p)
local notation "R" => PluginNonce × Bool
local notation "P" => PS.publicKey p.base k
local notation "holder" => PSDate.Config.issuedHolder (PSDatePm.Config.toConfig (scalar p)) base (rawMessages d) k v

open SharedBitWirePrivacy G2

private theorem mean_pure {A : Type} (x : A) (f : A → ℝ≥0∞) :
    Session.average (pure x) f = f x := by
  let : MeasurableSpace A := ⊤
  simp [Session.average]

private theorem mean_plus {A : Type} (draw : ProbComp A) (a : ℝ≥0∞) (f : A → ℝ≥0∞) :
    Session.average draw (fun x => a + f x) = a + Session.average draw f := by
  let : MeasurableSpace A := ⊤
  unfold Session.average
  rw [lintegral_add_left Measurable.of_discrete]
  simp

/-- Charge either a cover tailored to the chosen nonce and the actual
device points or just a bound on the number of cells. The infimum is an
analytical quantity, independent of the hidden credential. -/
noncomputable def price (i : R) (c : Table) : ℝ≥0∞ :=
  min (⨅ m, ⨅ _ : CacheSize c m, fee m)
    (⨅ sc, ⨅ ks, ⨅ _ : ScalarCover p i.1 c sc, ⨅ _ : PointCover c ks,
      (sc.card : ℝ≥0∞) / blsOrder + deviceContact ks + deviceLoss)

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem price_size (i : R) (c : Table) {m : ℕ} (size : CacheSize c m) :
    price p i c ≤ fee m := by
  refine (min_le_left _ _).trans ?_
  exact iInf_le_of_le m (iInf_le_of_le size le_rfl)

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem price_cover (i : R) (c : Table) (sc : Finset H) (ks : List P256Point)
    (hc : ScalarCover p i.1 c sc) (hk : PointCover c ks) :
    price p i c ≤ (sc.card : ℝ≥0∞) / blsOrder + deviceContact ks + deviceLoss := by
  refine (min_le_right _ _).trans ?_
  exact iInf_le_of_le sc (iInf_le_of_le ks (iInf_le_of_le hc (iInf_le_of_le hk le_rfl)))

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem price_empty (i : R) : price (GT := GT) p i (fun _ => none) ≤ deviceLoss := by
  refine (price_cover p i (GT := GT) (fun _ => none) ∅ [] (by simp [ScalarCover])
    (by simp [PointCover])).trans ?_
  simp [deviceContact]

local notation "real" => held p d e holder
local notation "ideal" => sample p e base P

include gen in
theorem price_valid (i : R) (c : Table) :
    tv (ideal i c) (real i c) ≤ price p i c := by
  let : MeasurableSpace (WalletResult p GT) := ⊤
  rw [tv,measureETVDist_comm]
  refine le_min (le_iInf fun m => le_iInf fun hm => ?_)
    (le_iInf fun sc => le_iInf fun ks => le_iInf fun hc => le_iInf fun hk => ?_)
  · exact single p d e base gen k v c m hm i
  · exact one_after p d i.1 e base c i.2 k v gen sc ks hc hk

noncomputable def total (z : Transcript p GT State) :=
  (z.1.map (fun row => price p row.1.1 row.1.2.2)).sum

omit [AddCommGroup GT] [Module BLSScalar GT] [DecidableEq (PSFour.Address GT 6 6 0)] in
theorem expected_total (call : Kernel R Table Y)
    (steps : List (Session.Step State Table R Y)) (s : State) (c : Table) :
    Session.average (Session.run call steps s c) (total p) =
      expected call (price p) steps s c := by
  induction steps generalizing s c with
  | nil => simp [Session.run,expected,mean_pure,total]
  | cons step steps ih =>
    rw [Session.run,expected,underBind]
    refine congrArg (Session.average _) ?_
    funext q
    rw [underBind,← mean_plus]
    refine congrArg (Session.average _) ?_
    funext y
    rw [underBind,← ih,← mean_plus]
    refine congrArg (Session.average _) ?_
    funext tail
    rw [mean_pure]
    simp only [total,List.map_cons,List.sum_cons]

include gen in
theorem charged_wallet (rs : List (Observer p GT State)) (s : State) (c : Table) :
    tv (Session.run ideal (rs.map Round.step) s c) (Session.run real (rs.map Round.step) s c) ≤
      Session.average (Session.run real (rs.map Round.step) s c) (total p) := by
  rw [expected_total]
  exact (adaptive _ _ _ _ _).trans
    (charge_expected _ _ _ _ (fun i t _ => price_valid p d e base gen k v i t)
      _ _ _ (all_choices p rs s c _))

local notation "C₃" => scalar p
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "X" => Setup.pair (profile := Profile.sharedBit) (registered p) e

variable (choose : PickDevice)
    (plan : PS.Public BlsG2 6 → List (Observer p GT State))
    (initial : PS.Public BlsG2 6 → State)

local notation "steps" => fun key => List.map Round.step (plan key)

private theorem under_draw {A B : Type} (p : ProbComp A) (f g : A → ProbComp B)
    (w : B → ℝ≥0∞) (h : ∀ a, tv (f a) (g a) ≤ Session.average (g a) w) :
    tv (p >>= f) (p >>= g) ≤ Session.average (p >>= g) w := by
  rw [underBind]
  exact (weighted p p f g _ (fun a _ => h a)).trans_eq (by rw [same,zero_add])

private theorem when_private {A B : Type} (p : ProbComp A) (f : ProbComp B) (g : A → ProbComp B)
    (w : B → ℝ≥0∞) (h : ∀ a, tv f (g a) ≤ Session.average (g a) w) :
    tv f (p >>= g) ≤ Session.average (p >>= g) w := by
  let : MeasurableSpace B := ⊤
  exact (measureETVDist_congr (EvalDistEq.bind_const p f).symm EvalDistEq.rfl).trans_le
    (under_draw p (fun _ => f) g w h)

noncomputable def cost (z : Visible p GT State) := total p z.2

include gen in
/-- The expected charge uses only the actual issued transcript, summed
over all calls. Thus repeated reads do not force a new cell and aborts
contribute exactly their actual post-call tables to the history. -/
theorem charged_issuance :
    tv (simulated p e base plan initial) (issued p e base choose plan initial) ≤
      Session.average (issued p e base choose plan initial) (cost p) := by
  rw [issued_law]
  unfold simulated PSDate.Config.publicKeys
  rw [bind_map_left]
  refine under_draw _ _ _ _ fun k => ?_
  let pk := PS.publicKey p.base k
  refine when_private _ _ _ _ fun a => ?_
  refine when_private _ _ _ _ fun v => ?_
  let w := (C₃).toConfig.issuedHolder base (rawMessages a) k v
  let c : Table := fun _ => none
  let l := Session.run (sample p e base pk) ((steps) pk) (initial pk) c
  let r := Session.run (held p a e w) ((steps) pk) (initial pk) c
  refine (postprocess l r (fun y => pure (pk,y))).trans ?_
  rw [underBind]
  simp only [mean_pure]
  exact charged_wallet p a e base gen k v (plan pk) (initial pk) c

include gen in
theorem charged_comparison (other : PickDevice) :
    tv (issued p e base choose plan initial) (issued p e base other plan initial) ≤
      Session.average (issued p e base choose plan initial) (cost p) +
      Session.average (issued p e base other plan initial) (cost p) := by
  let : MeasurableSpace (Visible p GT State) := ⊤
  exact (measureETVDist_triangle _ (simulated p e base plan initial) _).trans
    (add_le_add ((measureETVDist_comm _ _).trans_le
      (charged_issuance p e base gen choose plan initial))
      (charged_issuance p e base gen other plan initial))

theorem supported_cost (rs : List (Observer p GT State)) (s : State) (c : Table)
    {m : ℕ} (size : CacheSize c m) {z : Transcript p GT State}
    (h : z ∈ support (Session.run real (rs.map Round.step) s c)) :
    total p z ≤ schedule fee 36 rs m := by
  induction rs generalizing z m c s with
  | nil =>
    simp only [List.map_nil,Session.run,support_pure,Set.mem_singleton_iff] at h
    subst z
    simp [total,schedule]
  | cons a rs ih =>
    rw [List.map_cons,Session.run] at h
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨q,hq,y,hy,z,hz,rfl⟩ := h
    have before := (observer_effect a s c hq).2 m size
    have after := (heldAfter_extends p d q.1.1 e base q.2.2 q.1.2 k v hy).2 _ before
    rw [schedule]
    exact add_le_add (price_size p q.1 q.2.2 before) (ih _ _ after hz)

/-- Every individual real transcript costs at most the deterministic
schedule, including paths of repeated failures. -/
theorem issued_cost {z : Visible p GT State}
    (h : z ∈ support (issued p e base choose plan initial)) :
    cost p z ≤ schedule fee 36 (plan z.1) 0 := by
  rw [issued_law] at h
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨key,_,a,_,draw,_,y,hy,rfl⟩ := h
  exact supported_cost p a e base key draw _ _ _ ⟨[],le_rfl,by simp⟩ hy

variable (n : PluginNonce) (direct : Bool)
local notation "twoCalls" => fun _ : PS.Public BlsG2 6 =>
  [startCall p (GT := GT) n direct,revisit p e n direct]
local notation "fromZero" => fun _ : PS.Public BlsG2 6 => (none : Y)

/-- In this actual adaptive example the observer's one permitted read
cannot enlarge the cache. The first call pays just the original device
simulation error even when it fails. -/
theorem revisit_price {z : Visible p GT Y}
    (h : z ∈ support (issued p e base choose twoCalls fromZero)) :
    cost p z ≤ deviceLoss + fee 36 := by
  rw [issued_law] at h
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨key,hk,a,_,draw,hd,t,ht,rfl⟩ := h
  let c : Table := fun _ => none
  let w := (C₃).toConfig.issuedHolder base (rawMessages a) key draw
  let x : Prefix GT := (key,w,c,[rawMessages a])
  have hx : x ∈ support (issue p e base (rawMessages a)) := by
    rw [draw_law]
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff]
    exact ⟨key,hk,draw,hd,rfl⟩
  simp only [List.map_cons,List.map_nil,Session.run,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff] at ht
  obtain ⟨q,hq,y,hy,_,⟨j,hj,b,_,_,rfl,rfl⟩,rfl⟩ := ht
  simp [Round.step,startCall] at hq
  subst q
  have bound := (heldAfter_extends p a n e base c direct key draw hy).2 0
    ⟨[],le_rfl,by simp [c]⟩
  have sameTable : j.2.2 = y.2 := by
    change j ∈ support ((revisit p e n direct).step.ask y.1 y.2) at hj
    cases h₁ : y.1 with
    | none =>
      simp [h₁,Round.step,revisit] at hj
      rw [hj]
    | some oa =>
      obtain ⟨o,answers⟩ := oa
      have cache := ((prior_verified p a n e base c direct x hx y hy).2.2 o answers h₁).2 3
      rw [h₁,revisit_read _ _ _ _ _ _ _ cache,support_pure,Set.mem_singleton_iff] at hj
      rw [hj]
  simp only [cost,total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  exact add_le_add (price_empty p _) (price_size p _ _ (sameTable.symm ▸ bound))

include gen in
theorem revisit_sharp :
    tv (issued p e base choose twoCalls fromZero) (simulated p e base twoCalls fromZero) ≤
      deviceLoss + fee 36 := by
  let : MeasurableSpace (Visible p GT Y) := ⊤
  exact (measureETVDist_comm _ _).trans_le
    ((charged_issuance p e base gen choose twoCalls fromZero).trans
      (average_le _ _ (fun _ hz => revisit_price p e base choose n direct hz)))

end DeviceBinding.PSFour.Typed.Six.Persistent
