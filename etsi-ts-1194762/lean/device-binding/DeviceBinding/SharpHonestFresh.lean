-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestOnline

/-! Freshness of a holder-point and encoded-value pair is a different
event from freshness of its signed group point. The conversion below
exhibits the exact additional outcomes. A public enrollment certificate
only covers pairs allowed by the stated registration policy. Algebraic
validity alone does not give membership in that domain. -/

namespace DeviceBinding.SharpDate.Honest.Online
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec

variable {Raw St : Type} (p : Parameters) (x : BLSScalar) (policy : Policy Raw)

variable (w : Credential) (log : Log Raw)

def inputOf : Input := (w.holder • p.holderBase,w.value)

def FreshPair : Prop := inputOf p w ∉ inputs log

structure PointClaim where
  point : BlsG1
  authenticator : Signature

/-- This map sees only the supplied credential and public parameters. -/
def projectPoint : PointClaim :=
  ⟨signedPoint p (inputOf p w),(w.tag,w.exponent)⟩

def PointValid (claim : PointClaim) : Prop :=
  p.issuer = x • p.issuerBase ∧ p.issuerBase ≠ 0 ∧ p.holderBase ≠ 0 ∧
  claim.point ≠ 0 ∧ claim.authenticator.1 ≠ 0 ∧ x + claim.authenticator.2 ≠ 0 ∧
  (x + claim.authenticator.2) • claim.authenticator.1 = claim.point

def FreshPoint (claim : PointClaim) : Prop :=
  claim.point ∉ (inputs log).map (signedPoint p)

def SamePoint : Prop :=
  ∃ a ∈ log, a.input ≠ inputOf p w ∧
    signedPoint p a.input = signedPoint p (inputOf p w)

theorem projected_valid (valid : Issued p w x) :
    PointValid p x (projectPoint p w) := by
  refine ⟨valid.key,valid.issuerBase,valid.holderBase,?_,valid.tag,valid.factor,valid.signature⟩
  exact ne_of_eq_of_ne valid.signature.symm (smul_ne_zero valid.factor valid.tag)

theorem fresh_split (valid : Issued p w x) (fresh : FreshPair p w log) :
    PointValid p x (projectPoint p w) ∧
      (FreshPoint p log (projectPoint p w) ∨ SamePoint p w log) := by
  refine ⟨projected_valid p x w valid,?_⟩
  by_cases hit : signedPoint p (inputOf p w) ∈ (inputs log).map (signedPoint p)
  · obtain ⟨u,hu,eq⟩ := List.mem_map.mp hit
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    exact .inr ⟨a,ha,fun h => fresh (List.mem_map.mpr ⟨a,ha,h⟩),eq⟩
  · exact .inl hit

def Enrolled (u : Input) : Prop :=
  ∃ raw, request policy raw u.1 = some u

def Ineligible : Prop :=
  (inputOf p w).1 = 0 ∨
    ¬ ∃ m, policy.admits m (inputOf p w).1 = true ∧
      policy.encode m = some (inputOf p w).2

theorem ineligible_iff :
    Ineligible p policy w ↔ ¬ Enrolled policy (inputOf p w) := by
  constructor
  · rintro bad ⟨m,hm⟩
    obtain ⟨yes,nz,_,enc⟩ := (request_iff _ _ _ _).mp hm
    exact bad.elim nz (fun no => no ⟨m,yes,enc⟩)
  · intro no
    by_cases zero : (inputOf p w).1 = 0
    · exact .inl zero
    · refine .inr ?_
      rintro ⟨m,yes,enc⟩
      exact no ⟨m,(request_iff _ _ _ _).mpr ⟨yes,zero,rfl,enc⟩⟩

theorem zero_holder_iff (base : p.holderBase ≠ 0) :
    (inputOf p w).1 = 0 ↔ w.holder = 0 := by
  change w.holder • p.holderBase = 0 ↔ _
  exact ⟨fun h => by_contra (fun he => smul_ne_zero he base h),fun h => by rw [h,zero_smul]⟩

theorem logged_enrolled {a : Entry Raw} (ok : Logged p x policy a.raw a.input.1 a) :
    Enrolled policy a.input := by
  obtain ⟨_,_,_,admit,nz,_,encoded,_⟩ := ok
  exact ⟨a.raw,(request_iff _ _ _ _).mpr ⟨admit,nz,rfl,encoded⟩⟩

/-- This premise is restricted to the registered input set. It must
be justified by the application, not by signature correctness. -/
def Separates : Prop :=
  Set.InjOn (signedPoint p) {u | Enrolled policy u}

def Certified (lookup : BlsG1 → Option Input) : Prop :=
  ∀ m pk v, policy.admits m pk = true → pk ≠ 0 → policy.encode m = some v →
    lookup (signedPoint p (pk,v)) = some (pk,v)

theorem separates_of_certificate {lookup : BlsG1 → Option Input}
    (cert : Certified p policy lookup) : Separates p policy := by
  have inside (u : Input) (ok : Enrolled policy u) :
      lookup (signedPoint p u) = some u := by
    obtain ⟨m,hm⟩ := ok
    obtain ⟨yes,nz,_,enc⟩ := (request_iff _ _ _ _).mp hm
    exact cert m u.1 u.2 yes nz enc
  intro u hu v hv eq
  apply Option.some.inj
  exact (inside u hu).symm.trans ((congrArg lookup eq).trans (inside v hv))

theorem fresh_registered (sep : Separates p policy)
    (all : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (valid : Issued p w x) (fresh : FreshPair p w log)
    (enrolled : Enrolled policy (inputOf p w)) :
    PointValid p x (projectPoint p w) ∧ FreshPoint p log (projectPoint p w) := by
  obtain ⟨ok,claim⟩ := fresh_split p x w log valid fresh
  refine ⟨ok,claim.resolve_right ?_⟩
  rintro ⟨a,mem,ne,eq⟩
  exact ne (sep (logged_enrolled p x policy (all a mem)) enrolled eq)

theorem fresh_certified {lookup : BlsG1 → Option Input}
    (cert : Certified p policy lookup)
    (all : ∀ a ∈ log, Logged p x policy a.raw a.input.1 a)
    (valid : Issued p w x) (fresh : FreshPair p w log) :
    (PointValid p x (projectPoint p w) ∧ FreshPoint p log (projectPoint p w)) ∨
      Ineligible p policy w := by
  by_cases he : Enrolled policy (inputOf p w)
  · exact .inl (fresh_registered p x policy w log
      (separates_of_certificate p policy cert) all valid fresh he)
  · exact .inr ((ineligible_iff p policy w).mpr he)

end DeviceBinding.SharpDate.Honest.Online
