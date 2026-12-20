-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestFresh
import DeviceBinding.SharpHonestForward

/-! A public report conversion on the actual signing interface. No
point decoder, extra issuer oracle, signing secret or log is supplied
to the conversion. The additional events are scored by the challenger
on the same original run. These bounds assert no hardness assumption. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec

variable {Raw St : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)

variable {Out : Type} (client : Parameters → OracleComp (SignerSpec Raw) Out)
    (read : Parameters → Out → Option Credential)

def pointClient (params : Parameters) : OracleComp (SignerSpec Raw) (Option PointClaim) :=
  (fun y => (read params y).map (projectPoint params)) <$> client params

theorem point_calls (s : ℕ)
    (bound : IsQueryBoundP (client p) (fun t => t.isRight = true) s) :
    IsQueryBoundP (pointClient client read p) (fun t => t.isRight = true) s := by
  rwa [pointClient,isQueryBoundP_map_iff]

def converted (z : Out × Log Raw) : Option PointClaim × Log Raw :=
  ((read p z.1).map (projectPoint p),z.2)

theorem point_law :
    challenge p x policy (pointClient client read) =
      converted p read <$> challenge p x policy client := by
  simp only [pointClient,challenge,simulateQ_map,StateT.run_map,Functor.map_map]
  rfl

theorem challenge_logged {z} (hz : z ∈ support (challenge p x policy client)) :
    ∀ a ∈ z.2, Logged p x policy a.raw a.input.1 a := by
  rw [challenge,support_map] at hz
  obtain ⟨_,_,rfl⟩ := hz
  exact fun a ha => (logged p x policy ha).1

def PairWin (z : Out × Log Raw) : Prop :=
  ∃ w, read p z.1 = some w ∧ Issued p w x ∧ FreshPair p w z.2

def PointWin (z : Option PointClaim × Log Raw) : Prop :=
  ∃ y, z.1 = some y ∧ PointValid p x y ∧ FreshPoint p z.2 y

def CollisionWin (z : Out × Log Raw) : Prop :=
  ∃ w, read p z.1 = some w ∧ Issued p w x ∧ FreshPair p w z.2 ∧ SamePoint p w z.2

def InvalidWin (z : Out × Log Raw) : Prop :=
  ∃ w, read p z.1 = some w ∧ Issued p w x ∧ FreshPair p w z.2 ∧ Ineligible p policy w

/-- Point freshness and same-point collision are disjoint, and account
exactly for the stronger pair event on this public conversion. -/
theorem point_iff (z : Out × Log Raw) :
    PointWin p x (converted p read z) ↔
      PairWin p x read z ∧ ¬ CollisionWin p x read z := by
  constructor
  · rintro ⟨y,hy,ok,fresh⟩
    obtain ⟨w,hw,rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨key,ib,hb,_,nz,den,sig⟩ := ok
    have pair : FreshPair p w z.2 := fun mem =>
      fresh (List.mem_map.mpr ⟨inputOf p w,mem,rfl⟩)
    refine ⟨⟨w,hw,⟨key,ib,hb,nz,den,sig⟩,pair⟩,?_⟩
    rintro ⟨w',hw',_,_,a,ha,_,eq⟩
    obtain rfl := Option.some.inj (hw.symm.trans hw')
    exact fresh (List.mem_map.mpr ⟨a.input,List.mem_map.mpr ⟨a,ha,rfl⟩,eq⟩)
  · rintro ⟨⟨w,hw,valid,fresh⟩,notCollision⟩
    obtain ⟨ok,split⟩ := fresh_split _ _ _ _ valid fresh
    exact ⟨_,by simp [converted,hw],ok,split.resolve_right
      (fun clash => notCollision ⟨w,hw,valid,fresh,clash⟩)⟩

theorem exact_reduction :
    Pr{let z ← challenge p x policy client}[PairWin p x read z] =
      Pr{let z ← challenge p x policy (pointClient client read)}[PointWin p x z] +
      Pr{let z ← challenge p x policy client}[CollisionWin p x read z] := by
  rw [point_law,prEvent_map,prEvent_eq_prEvent_and_add_prEvent_and_not
    (challenge p x policy client) (PairWin p x read) (CollisionWin p x read),add_comm]
  congr 1
  · exact prEvent_congr _ _ _ (fun z => (point_iff _ _ _ z).symm)
  · exact prEvent_congr _ _ _ (fun z => ⟨And.right,fun h => by
      obtain ⟨w,hw,valid,fresh,clash⟩ := h
      exact ⟨⟨w,hw,valid,fresh⟩,w,hw,valid,fresh,clash⟩⟩)

theorem registered_bound (sep : Separates p policy) :
    Pr{let z ← challenge p x policy client}[PairWin p x read z] ≤
      Pr{let z ← challenge p x policy (pointClient client read)}[PointWin p x z] +
      Pr{let z ← challenge p x policy client}[InvalidWin p x policy read z] := by
  rw [exact_reduction]
  refine add_le_add le_rfl (prEvent_mono_of_support _ _ _ ?_)
  rintro z hz ⟨w,hw,valid,fresh,a,ha,ne,eq⟩
  refine ⟨w,hw,valid,fresh,(ineligible_iff _ _ _).mpr ?_⟩
  intro allowed
  exact ne (sep (logged_enrolled p x policy
    (challenge_logged _ _ _ _ hz a ha)) allowed eq)

end DeviceBinding.SharpDate.Honest.Online
