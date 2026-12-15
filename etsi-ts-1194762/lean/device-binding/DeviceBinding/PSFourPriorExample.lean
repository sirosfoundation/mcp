-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.PSFourPriorWallet
import DeviceBinding.PSFourOwnPositive

/-! # One occupied native device query on a real issuing path, and one unreachable tag -/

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

open Socket.OracleObservation RootProgramming

/-- A table reachable by one ordinary observer query. -/
def oneReply (address : H) (answer : A) : Cache H A :=
  Function.update (fun _ => none) address (some answer)

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem one_read (address : H) (answer : A) :
    (answer,oneReply address answer) ∈ support ((roStep address).run (fun _ => none)) ∧
    (roStep address).run (oneReply address answer) = pure (answer,oneReply address answer) := by
  constructor
  · rw [roStep_run_fresh _ _ rfl,support_map]
    exact ⟨answer,by simp,rfl⟩
  · exact Derived.roStep_run_cached _ _ (Function.update_self ..)

omit [AddCommGroup GT] [Module BLSScalar GT] in
theorem one_replay {Y : Type} (client : Program H A Y)
    (z : Y × Cache H A) (hz : z ∈ support ((simulateQ roImpl client).run (fun _ => none)))
    (address : H) (answer : A) (cached : z.2 address = some answer) :
    z ∈ support ((simulateQ roImpl client).run (oneReply address answer)) := by
  have sub : Extends z.2 (oneReply address answer) := by
    intro k v h
    by_cases e : k = address
    · subst k
      simp only [oneReply,Function.update_self,Option.some.injEq] at h
      exact h ▸ cached
    · simp [oneReply,e] at h
  have same : merge (oneReply address answer) z = z := by
    refine Prod.ext rfl (funext fun k => ?_)
    change joinTable (oneReply address answer) z.2 k = z.2 k
    unfold joinTable
    cases h : oneReply address answer k with
    | none => rfl
    | some a => exact (sub _ _ h).symm
  have clean : ¬Clashes (oneReply address answer) z.2 := by
    rintro ⟨i,a,b,ha,hb,ne⟩
    exact ne (Option.some.inj ((sub i a ha).symm.trans hb))
  exact same ▸ replay _ client z hz clean

/-- The BBS scalar tag cannot be queried by the PS address, DATE,
pseudonym, or native device. It is a legal, nonempty initial cache. -/
theorem unused_tag (direct : Bool) (k : PS.Secret BLSScalar 6) (v : BLSScalarˣ)
    (payload : ByteArray) (answer : A) :
    let prior := oneReply (GT := GT) (.inr (scalarKey 0 payload)) answer
    heldAfter p d n e base prior direct k v =ᵈ
      merge prior <$> heldAfter p d n e base (fun _ => none) direct k v := by
  intro prior
  refine disjoint_after p d n e base prior direct k v ?_ ?_
  · intro x digest _ seen
    have eq : Setup.translate x = (.inr (scalarKey 0 payload) : H) := by
      by_contra ne
      simp [prior,oneReply,ne] at seen
    rcases x with a | ⟨j,b⟩
    · cases eq
    have role := congrArg mixedAddressRole (Sum.inr.inj eq)
    rw [scalarKey_role,scalarKey_role] at role
    have ident := mixedAddress_identifies_slot _ _ _ _ role
    exact False.elim (Fin.succ_ne_zero j (Fin.castSucc_injective _ ident))
  · intro f seen
    have ne : (Sum.inr ((mixedEncoder registeredDevicePointEncoding).address f) : H) ≠
        .inr (scalarKey 0 payload) := by intro h; cases h
    simp [prior,oneReply,ne] at seen

private theorem entered_cell {K V Y : Type} [DecidableEq K] [SampleableType V]
    (cs : List (Candidate K V Y)) (initial : Cache K V) {out : Result K V Y}
    (ho : out ∈ support (RootProgramming.lazy cs initial)) (k : K) (v : V)
    (cell : out.cache k = some v) : initial k = some v ∨ (k,v) ∈ out.entered := by
  induction cs generalizing initial out with
  | nil =>
    simp [RootProgramming.lazy] at ho
    subst out
    exact Or.inl cell
  | cons c tail ih =>
    rw [RootProgramming.Client.lazyStep,mem_support_bind_iff] at ho
    obtain ⟨a,_,ho⟩ := ho
    have one : Function.update initial c.key (some a) k = some v →
        initial k = some v ∨ (k,v) = (c.key,a) := by
      by_cases h : k = c.key
      · subst k
        simp
        exact fun e => Or.inr e.symm
      · simp [h]
    cases response : c.respond a with
    | none =>
      rw [response,support_map] at ho
      obtain ⟨rest,hr,rfl⟩ := ho
      rcases ih _ hr cell with now | later
      · exact (one now).imp_right (fun h => List.mem_cons.mpr (Or.inl h))
      · exact Or.inr (List.mem_cons.mpr (Or.inr later))
    | some y =>
      rw [response,support_pure,Set.mem_singleton_iff] at ho
      subst out
      exact (one cell).imp_right (fun h => List.mem_singleton.mpr h)

local notation "width" => count (cfg := cfg) request domain pts p.pg 128 32 p.digest n
/-- Transport the exact list of attempted full replies across the
four-limb index equality already used by the native wallet. -/
noncomputable def deviceReads (z : Attempt p d n r) : List (Key × Reply 4) :=
  z.entered.map (fun x => (x.1,cast (congrArg Reply width) x.2))

theorem device_read (z : Attempt p d n r) (hz : z ∈ support (device p d n r))
    (key : Key) (answer : A) (cached : widen (cfg := cfg) width z.cache key = some answer) :
    (key,answer) ∈ deviceReads p d n r z := by
  unfold widen at cached
  obtain ⟨a,cell,rfl⟩ := Option.map_eq_some_iff.mp cached
  refine List.mem_map.mpr ⟨(key,a),?_,rfl⟩
  unfold device realMixed at hz
  rw [NativeRootClient.actual,mem_support_bind_iff] at hz
  obtain ⟨u,_,hr⟩ := hz
  rw [support_map] at hr
  obtain ⟨result,hresult,rfl⟩ := hr
  exact (entered_cell _ _ hresult key a cell).resolve_left (by simp)

variable (direct : Bool)
    (w : PSDate.Holder 6 RawIssuerMessage)
    (t : (scalar p).Tape)
    (z : Attempt p d n t.two.opening)
local notation "points" => PS.commitments p.pg id (messages d) t.two.opening
local notation "table" => deviceTable p d n t.two.opening z
local notation "call" => deviceCall (GT := GT) p d n t.two.opening

/-- A witness to the two consecutive stages of the actual phase, with the
unfiltered intermediate device cache and no intervening verifier. -/
def LivePath (y : WalletResult p GT) : Prop :=
  t ∈ support (tapes p direct) ∧ (scalar p).keep t.mask = true ∧
    ((z.view,z.entered),table) ∈ support ((simulateQ roImpl call).run old) ∧
    y ∈ support ((simulateQ roImpl (afterDevice p n e w t points z.view)).run table)

theorem path_phase {y : WalletResult p GT}
    (path : LivePath p d n e old direct w t z y) :
    y ∈ support ((simulateQ roImpl (phase p d n e w direct)).run old) := by
  obtain ⟨ht,hk,hz,hy⟩ := path
  rw [phase,simulateQ_bind,StateT.run_bind,roImpl_liftComp,bind_map_left,mem_support_bind_iff]
  refine ⟨t,ht,?_⟩
  simp only [typedAttempt,hk,ite_true,launch,simulateQ_bind,StateT.run_bind,mem_support_bind_iff]
  exact ⟨_,hz,hy⟩

/-- For either mask policy and any supported issuance there is a legal
one-cell prefix and an accepted continuation that really hits that cell.
The query is already in the device trace, before the final four reads.
This is a support statement, not an ability to predict the next address. -/
theorem reaches_device (salt : SaltBound p n)
    (x : Prefix GT) (hx : x ∈ support (issue p e base (rawMessages d))) :
    ∃ (u : (scalar p).Tape) (result : Attempt p d n u.two.opening)
      (o : (registered p).Packet) (a : Fin 4 → Reply 4) (last : Cache H (Reply 4)),
      let key := (S).codec.mixedHashIn o.message o.first
      let addr := (Sum.inr key : H)
      let previous := oneReply addr (a 3)
      let y : WalletResult p GT := (some (o,a),last)
      (a 3,previous) ∈ support ((roStep addr).run (fun _ => none)) ∧
      previous addr = some (a 3) ∧
      (key,a 3) ∈ deviceReads p d n u.two.opening result ∧
      LivePath p d n e (fun _ => none) direct x.2.1 u result y ∧
      LivePath p d n e previous direct x.2.1 u result y ∧
      y ∈ support ((simulateQ roImpl (phase p d n e x.2.1 direct)).run previous) ∧
      x.2.2.2 = [rawMessages d] ∧
      (S).AcceptsPacket (profile := .sharedBit) e Subtype.val (x.1,x.2.2.2,n,o,a) ∧
      ∀ j, last ((S).keys e o j) = some (a j) := by
  obtain ⟨_,ho,hr⟩ := release_exists p d n direct salt
  obtain ⟨⟨u,result⟩,rfl,hk,U,s,K,tr,body,xs,v,_,_,hv,ok⟩ := actual p d n direct ho hr
  have hz := supported_draw p d n direct ho
  have hu : u ∈ support (tapes p direct) := by
    unfold run at ho
    erw [mem_support_bind_iff] at ho
    obtain ⟨u',hu',entry⟩ := ho
    unfold gated at entry
    split at entry
    · simp only [tryDevice,support_map,Set.mem_image] at entry
      obtain ⟨_,⟨b,_,rfl⟩,eq⟩ := entry
      cases Option.some.inj eq
      exact hu'
    · simp at entry
  let c : Cache H A := deviceTable p d n u.two.opening result
  let keys := (S).walletQueries e x.2.1 n u p.cyclic v.msg v.head
  obtain ⟨⟨a,last⟩,ha⟩ := support_nonempty ((simulateQ roImpl (WordReader.collect keys)).run c)
  let o := (S).walletPacket x.2.1 n u p.cyclic v.msg v.head v.responses a
  let y : WalletResult p GT := (some (o,a),last)
  have fresh : LivePath p d n e (fun _ => none) direct x.2.1 u result y := by
    refine ⟨hu,hk,?_,?_⟩
    · rw [deviceCall_empty,support_map]
      exact ⟨result,hz,rfl⟩
    · simp only [afterDevice,hv,lastFour,simulateQ_map,StateT.run_map,support_map,
        Set.mem_image,simulateQ_bind,StateT.run_bind,mem_support_bind_iff,
        simulateQ_pure,StateT.run_pure,support_pure,Set.mem_singleton_iff]
      exact ⟨_,⟨_,ha,rfl⟩,rfl⟩
  let addr : H := .inr ((S).codec.mixedHashIn v.msg v.head)
  obtain ⟨b,hb,_⟩ := ok.2.2.2.2.2
  have prev : c addr = some b := hb
  obtain ⟨reads,kept⟩ := WordReader.collect_run_support keys c ha
  have eq : keys 3 = addr := by
    change keys (Fin.last 3) = _
    simp only [keys,Setup.walletQueries,Fin.lastCases_last,addr]
  have same : a 3 = b := by
    have lookup : last (keys 3) = some (a 3) := reads 3
    rw [eq] at lookup
    exact Option.some.inj (lookup.symm.trans (kept _ _ prev))
  rw [← same] at prev hb
  have warm : LivePath p d n e (oneReply addr (a 3)) direct x.2.1 u result y :=
    ⟨hu,hk,one_replay _ _ fresh.2.2.1 addr (a 3) prev,fresh.2.2.2⟩
  obtain ⟨empty,issued,_⟩ := issued_inputs p d e base x hx
  have reach := path_phase p d n e _ direct _ _ _ fresh
  rw [← empty] at reach
  obtain ⟨valid,cells⟩ := phase_support p d n e base direct x hx y reach o a rfl
  exact ⟨u,result,o,a,last,(one_read addr (a 3)).1,Function.update_self ..,
    device_read p d n u.two.opening result hz _ (a 3) hb,fresh,warm,
    path_phase p d n e _ direct _ _ _ warm,issued,valid,cells⟩

end DeviceBinding.PSFour.Typed.Six
