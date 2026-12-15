-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPersistentIssued

/-! # Read every released credential back from the final persistent table -/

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

local notation "C₃" => scalar p
local notation "J" => PSDate.Config.signer (PSDatePm.Config.toConfig (scalar p)) e base
local notation "X" => Setup.pair (profile := Profile.sharedBit) (registered p) e

variable (choose : PickDevice)
    (plan : PS.Public BlsG2 6 → List (Observer p GT State))
    (initial : PS.Public BlsG2 6 → State)

local notation "steps" => fun key => List.map Round.step (plan key)

abbrev Row (p : Provision) (GT State : Type) :=
  ((PluginNonce × Bool) × State × Cache (PSFour.Address GT 6 6 0) (Reply 4)) × WalletResult p GT

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem reached (call : Kernel R Table Y)
    (rs : List (Observer p GT State)) (s : State) (c : Table) {z : Transcript p GT State}
    (h : z ∈ support (Session.run call (rs.map Round.step) s c)) :
    z.1.length = rs.length ∧ ∀ row ∈ z.1, row.2 ∈ support (call row.1.1 row.1.2.2) := by
  induction rs generalizing z c s with
  | nil =>
    simp only [List.map_nil,Session.run,support_pure,Set.mem_singleton_iff] at h
    subst z
    simp
  | cons a rs ih =>
    rw [List.map_cons,Session.run] at h
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
    obtain ⟨q,_,y,hy,z,hz,rfl⟩ := h
    obtain ⟨size,later⟩ := ih _ _ hz
    refine ⟨congrArg Nat.succ size,fun row hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hrow
    · exact hy
    · exact later row hrow

omit [DecidableEq (PSFour.Address GT 6 6 0)] [AddCommGroup GT] [Module BLSScalar GT] in
theorem final_extends (rows : List (Row p GT State)) (c last : Table)
    (h : Follows (fun a b => Extends b a) c rows last) :
    Extends last c ∧ ∀ row ∈ rows, Extends last row.2.2 := by
  induction rows generalizing c with
  | nil =>
    change last = c at h
    exact ⟨by rw [h]; exact fun _ _ he => he,by simp⟩
  | cons a rows ih =>
    rcases a with ⟨q,y⟩
    obtain ⟨before,after,rest⟩ := h
    obtain ⟨newer,later⟩ := ih _ rest
    refine ⟨fun i v hi => newer i v (after i v (before i v hi)),fun row hr => ?_⟩
    rcases List.mem_cons.mp hr with rfl | hrow
    · exact newer
    · exact later row hrow

/-- An outcome law for the full, unfiltered observer. All released
packets are accepted under the recorded nonce and one issued credential.
Every recorded answer, including a failed call's cache entries, still
agrees with the final table. A stop does not terminate the history. -/
theorem issued_trace {z : Visible p GT State}
    (h : z ∈ support (issued p e base choose plan initial)) :
    z.2.1.length = (plan z.1).length ∧
    Follows (fun a b => Extends b a) (fun _ => none) z.2.1 z.2.2.2 ∧
    ∃ a ∈ support (choose z.1), ∃ x ∈ support (issue p e base (rawMessages a)),
      x.2.1.key = z.1 ∧ x.2.2.2 = [rawMessages a] ∧
      ∀ row ∈ z.2.1, row.2 ∈ support (held p a e x.2.1 row.1.1 row.1.2.2) ∧
        Extends z.2.2.2 row.2.2 ∧
        ∀ o b, row.2.1 = some (o,b) →
          Verifies p e (z.1,row.1.1.1,some (o,z.2.2.2)) ∧
          reads p e o row.2.2 = b ∧ reads p e o z.2.2.2 = b := by
  rw [issued_law] at h
  simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨key,hkey,a,ha,draw,hd,y,hy,rfl⟩ := h
  let pk := PS.publicKey p.base key
  let w := (C₃).toConfig.issuedHolder base (rawMessages a) key draw
  let start : Table := fun _ => none
  let x : Prefix GT := (key,w,start,[rawMessages a])
  have hx : x ∈ support (issue p e base (rawMessages a)) := by
    rw [draw_law]
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff]
    exact ⟨key,hkey,draw,hd,rfl⟩
  obtain ⟨size,laws⟩ := reached p (held p a e w) (plan pk) (initial pk) start hy
  have persistent := kept p a e base key draw (plan pk) (initial pk) start hy
  have ends := (final_extends p y.1 start y.2.2 persistent).2
  refine ⟨size,persistent,a,ha,x,hx,rfl,rfl,fun row hr => ?_⟩
  have law := laws row hr
  refine ⟨law,ends row hr,fun o b given => ?_⟩
  obtain ⟨_,_,verified⟩ := prior_verified p a row.1.1.1 e base row.1.2.2 row.1.1.2 x hx row.2 law
  obtain ⟨ok,cells⟩ := verified o b given
  have remain : ∀ i, y.2.2 ((registered p).keys e o i) = some (b i) :=
    fun i => ends row hr _ _ (cells i)
  have readNow : reads p e o row.2.2 = b := by
    funext j
    simp only [reads,cells,Option.getD_some]
  have readLast : reads p e o y.2.2 = b := by
    funext j
    simp only [reads,remain,Option.getD_some]
  refine ⟨?_,readNow,readLast⟩
  simp only [Verifies,readLast]
  exact ⟨remain,ok⟩

theorem simulated_trace {z : Visible p GT State}
    (h : z ∈ support (simulated p e base plan initial)) :
    z.2.1.length = (plan z.1).length ∧
    Follows (fun a b => Extends b a) (fun _ => none) z.2.1 z.2.2.2 ∧
    ∀ row ∈ z.2.1, Extends z.2.2.2 row.2.2 := by
  simp only [simulated,mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at h
  obtain ⟨pk,_,y,hy,rfl⟩ := h
  have persistent := kept_sim p e base (plan pk) (initial pk) (fun _ => none) pk hy
  exact ⟨(reached p (sample p e base pk) (plan pk) (initial pk) _ hy).1,persistent,
    (final_extends p y.1 _ _ persistent).2⟩

end DeviceBinding.PSFour.Typed.Six.Persistent
