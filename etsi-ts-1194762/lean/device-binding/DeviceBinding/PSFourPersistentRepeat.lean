-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPersistentTrace
import DeviceBinding.PSFourPriorExample

/-! # An adaptive reread between two supported shared-bit presentations -/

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

open PriorReplay Star

/-- A supported execution can recur with any larger consistent table,
using the same entries. This concerns support only. No independence of
two executions' replies is used. It also covers failing programs. -/
theorem reuse {I V T : Type} [DecidableEq I] [SampleableType V]
    (client : Program I V T) (start : Cache I V) {t : T} {c : Cache I V}
    (h : (t,c) ∈ support ((simulateQ roImpl client).run start))
    (last : Cache I V) (sub : Extends last c) :
    (t,last) ∈ support ((simulateQ roImpl client).run last) := by
  have join : ∀ l, Extends last l → joinTable last l = last := by
    intro l ext
    funext j
    unfold joinTable
    cases e : l j with
    | none => cases last j <;> rfl
    | some a => rw [ext j a e]; rfl
  have sub' : Extends last start := fun i v hi =>
    sub i v ((supported_fixed client start c t h).1 i v hi)
  have clean : ¬Clashes last c := by
    rintro ⟨i,a,b,ha,hb,ne⟩
    exact ne (Option.some.inj (ha.symm.trans (sub i b hb)))
  have B := mass last client start (· = (t,last))
  rw [join _ sub'] at B
  have eq : merge last (t,c) = (t,last) := Prod.ext rfl (join _ sub)
  obtain ⟨_,hz,rfl⟩ := (prEvent_pos_iff _ _).mp
    (lt_of_lt_of_le ((prEvent_pos_iff _ _).mpr ⟨(t,c),h,eq,clean⟩) B)
  exact hz

variable (n : PluginNonce) (direct : Bool)

def startCall : Observer p GT Y where
  ask _ _ := pure ((n,direct),none)
  queries := 0
  bound _ _ := isQueryBoundP_pure _ _ 0
  observe _ _ y := y.1

/-- If the previous presentation succeeded, ask for its device
challenge and record what the shared oracle returns. In either case
make another presentation request. -/
noncomputable def revisit : Observer p GT Y where
  ask s _ := match s with
    | none => pure ((n,direct),none)
    | some (o,a) => do
      let r ← WordReader.ask ((registered p).keys e o 3)
      pure ((n,direct),some (o,Function.update a 3 r))
  queries := 1
  bound s _ := by
    rcases s with _ | ⟨o,a⟩
    · exact isQueryBoundP_pure _ _ 1
    · simp only [WordReader.ask,isQueryBoundP_query_bind_iff]
      exact ⟨by simp,fun _ => isQueryBoundP_pure _ _ _⟩
  observe _ _ y := y.1

theorem revisit_read (o : (registered p).Packet) (a : Fin 4 → Reply 4) (last : Table)
    (cached : last ((registered p).keys e o 3) = some (a 3)) :
    (revisit p e n direct).step.ask (some (o,a)) last =
      pure ((n,direct),some (o,a),last) := by
  simp only [revisit,Round.step,WordReader.ask,simulateQ_bind,simulateQ_spec_query,
    roImpl,StateT.run_bind,simulateQ_pure,StateT.run_pure]
  rw [Derived.roStep_run_cached _ _ cached]
  simp

local notation "plan" => fun _ : PS.Public BlsG2 6 =>
  [startCall p (GT := GT) n direct,revisit p e n direct]
local notation "fromZero" => fun _ : PS.Public BlsG2 6 => (none : Y)
include gen in
theorem revisit_cost (choose : PickDevice) :
    tv (issued p e base choose plan fromZero) (simulated p e base plan fromZero) ≤
      fee 0 + fee 37 := by
  refine issued_schedule p e base gen choose plan fromZero _ fun _ => ?_
  simp only [schedule,add_zero]
  exact le_rfl


/-- Every supported wallet outcome, including an abort with its
actual cache, can recur in the two-call experiment. A release triggers
the adaptive device reread. This support statement does not lower-bound
the probability of seeing a particular repeated outcome. -/
theorem revisit_history (x : Prefix GT) (hx : x ∈ support (issue p e base (rawMessages d)))
    (y : Y) (last : Table)
    (fresh : (y,last) ∈ support (held p d e x.2.1 (n,direct) (fun _ => none))) :
    let first := (((n,direct),none,(fun _ => none)),y,last)
    let second := (((n,direct),y,last),y,last)
    (x.2.1.key,[first,second],y,last) ∈
      support (issued p e base (fun _ => pure d) plan fromZero) := by
  intro first second
  obtain ⟨empty,_,_⟩ := issued_inputs p d e base x hx
  have again := reuse (phase p d n e x.2.1 direct) (fun _ => none)
    (t := y) (c := last) fresh last (fun _ _ h => h)
  rw [fixed_issued,mem_support_bind_iff]
  refine ⟨x,hx,?_⟩
  rw [empty,mem_support_bind_iff]
  refine ⟨([first,second],y,last),?_,by simp⟩
  simp only [List.map_cons,List.map_nil,Session.run,mem_support_bind_iff,support_pure,
    Set.mem_singleton_iff]
  refine ⟨first.1,?_,first.2,fresh,([second],y,last),?_,rfl⟩
  · simp [first,Round.step,startCall]
  refine ⟨second.1,?_,second.2,again,([],y,last),rfl,rfl⟩
  change ((n,direct),y,last) ∈
    support ((revisit p e n direct).step.ask (y) last)
  rcases y with _ | ⟨o,a⟩
  · simp [Round.step,revisit]
  · have cache := ((prior_verified p d n e base (fun _ => none) direct x hx
      (some (o,a),last) fresh).2.2 o a rfl).2 3
    rw [revisit_read _ _ _ _ _ _ _ cache]
    simp

/-- Both invocations can use the actual native device routine with
the same list of entered addresses and answers. The second runs on
the entire table left by the first, including its scalar queries. -/
theorem revisit_possible (salt : SaltBound p n)
    (x : Prefix GT) (hx : x ∈ support (issue p e base (rawMessages d))) :
    ∃ (u : (scalar p).Tape) (z : Attempt p d n u.two.opening)
      (o : (registered p).Packet) (a : Fin 4 → Reply 4) (last : Table),
      let first := (((n,direct),none,(fun _ => none)),some (o,a),last)
      let second := (((n,direct),some (o,a),last),some (o,a),last)
      let key := (registered p).codec.mixedHashIn o.message o.first
      let pts := PS.commitments p.pg id (messages d) u.two.opening
      (x.2.1.key,[first,second],some (o,a),last) ∈
        support (issued p e base (fun _ => pure d) plan fromZero) ∧
      (key,a 3) ∈ deviceReads p d n u.two.opening z ∧ last (.inr key) = some (a 3) ∧
      LivePath p d n e (fun _ => none) direct x.2.1 u z (some (o,a),last) ∧
      ((z.view,z.entered),last) ∈
        support ((simulateQ roImpl (deviceCall p d n u.two.opening)).run last) ∧
      (some (o,a),last) ∈
        support ((simulateQ roImpl (afterDevice p n e x.2.1 u pts z.view)).run last) ∧
      (registered p).AcceptsPacket (profile := .sharedBit) e Subtype.val
        (x.1,x.2.2.2,n,o,a) := by
  obtain ⟨u,z,o,a,last,_,_,queried,fresh,_,_,_,ok,cells⟩ :=
    reaches_device p d n e base direct salt x hx
  have law := path_phase p d n e _ direct _ _ _ fresh
  have dev := fresh.2.2.1
  have finish := fresh.2.2.2
  have ext := (supported_fixed _ _ last (some (o,a)) finish).1
  refine ⟨u,z,o,a,last,
    revisit_history p d e base n direct x hx (some (o,a)) last law,
    queried,?_,fresh,reuse _ _ dev last ext,reuse _ _ finish last (fun _ _ h => h),ok⟩
  · exact cells 3

end DeviceBinding.PSFour.Typed.Six.Persistent
