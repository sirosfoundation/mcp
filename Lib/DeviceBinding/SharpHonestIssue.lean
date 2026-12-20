-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestLoss

/-! A one-call typed issuance interface. The issuer receives the raw
record and the holder's point, and checks admission and encoding. Its
successful record names the fixed issuer and domain alongside the raw
record, the actual signed input and the returned tag and exponent. The
domain labels the log here. No serialization or domain derivation from
the label is specified. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open OracleComp OracleSpec ENNReal

structure Policy (Raw : Type) where
  admits : Raw → BlsG1 → Bool
  encode : Raw → Option BLSScalar

structure Entry (Raw : Type) where
  issuer : BlsG1
  domain : Octets
  raw : Raw
  input : Input
  reply : Signature

variable {Raw : Type} (p : Parameters) (d : Request) (x : BLSScalar)
    (policy : Policy Raw) (m : Raw) (pk : BlsG1)

def request : Option Input :=
  if policy.admits m pk && decide (pk ≠ 0) then
    (policy.encode m).map (fun v => (pk,v))
  else none

def issue (e : BLSScalar) : Option (Entry Raw) := do
  let u ← request policy m pk
  let σ ← sign p x u e
  pure ⟨p.issuer,p.domain,m,u,σ⟩

theorem request_iff (u : Input) :
    request policy m pk = some u ↔ policy.admits m pk = true ∧
      pk ≠ 0 ∧ u.1 = pk ∧ policy.encode m = some u.2 := by
  rcases u with ⟨k,v⟩
  unfold request
  cases h : policy.encode m <;>
    simp [and_assoc,eq_comm (a := k)]

def Logged (a : Entry Raw) : Prop :=
  a.issuer = p.issuer ∧ a.domain = p.domain ∧ a.raw = m ∧
    policy.admits m pk = true ∧ pk ≠ 0 ∧ a.input.1 = pk ∧
    policy.encode m = some a.input.2 ∧
    sign p x a.input a.reply.2 = some a.reply ∧
    a.reply.1 ≠ 0 ∧ x + a.reply.2 ≠ 0 ∧
    (x + a.reply.2) • a.reply.1 = signedPoint p a.input

theorem exact_entry (e : BLSScalar) {a : Entry Raw}
    (ok : issue p x policy m pk e = some a) :
    a.reply.2 = e ∧ Logged p x policy m pk a := by
  unfold issue at ok
  cases h : request policy m pk with
  | none => simp [h] at ok
  | some u =>
    obtain ⟨admit,nz,point,encoded⟩ := (request_iff policy m pk u).mp h
    cases s : sign p x u e with
    | none => simp [h,s] at ok
    | some σ =>
      simp [h,s] at ok
      subst a
      obtain ⟨eq,tag,den,sig⟩ := signed p x u e s
      refine ⟨eq,rfl,rfl,rfl,admit,nz,point,encoded,?_,tag,den,sig⟩
      change sign p x u σ.2 = some σ
      rw [eq,s]

variable (h v : BLSScalar)

/-- Assumptions on the raw request, before sampling signing randomness.
They do not require a credential, issuance success, or a valid presentation. -/
structure Admissible : Prop where
  admits : policy.admits m pk = true
  encode : policy.encode m = some v
  holder : h ≠ 0
  point : pk = h • p.holderBase
  numerator : signedPoint p (pk,v) ≠ 0
  lower : d.lo ≤ v.val
  upper : v.val ≤ d.hi

variable (setup : Setup p x) (ok : Admissible p d policy m pk h v)
include setup ok

theorem request_eq : request policy m pk = some (pk,v) :=
  (request_iff _ _ _ _).mpr ⟨ok.admits,
    ne_of_eq_of_ne ok.point (smul_ne_zero ok.holder setup.holderBase),rfl,ok.encode⟩

theorem issue_loss :
    Pr{let e ← $ᵗ BLSScalar}[issue p x policy m pk e = none] = fee := by
  refine (prEvent_congr _ _ _ (fun e => ?_)).trans (signing_loss p x _ ok.numerator)
  cases s : sign p x (pk,v) e <;> simp [issue,request_eq p d x policy m pk h v setup ok,s]

theorem ready_of_issue (e : BLSScalar) {a : Entry Raw}
    (s : issue p x policy m pk e = some a) :
    a.input = (pk,v) ∧ Ready p d (credential h a.input a.reply) x := by
  have log := (exact_entry p x policy m pk e s).2
  obtain ⟨_,_,_,_,_,point,encoded,sig,_⟩ := log
  have eq : a.input = (pk,v) := Prod.ext point (Option.some.inj (encoded.symm.trans ok.encode))
  refine ⟨eq,issued p x a.input a.reply.2 setup h (point.trans ok.point) sig,
    setup.issuer,ok.holder,?_,?_⟩
  · rw [eq]
    exact ok.lower
  · rw [eq]
    exact ok.upper

end DeviceBinding.SharpDate.Honest
