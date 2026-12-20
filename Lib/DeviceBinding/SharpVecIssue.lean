-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecWallet

/-! A successful log entry preserves the original raw vector and public
holder point. Policy, encoding and numerator depend only on the
public input to the signer, independently of its signing draw. No guard is assumed to pass on that draw. -/

namespace DeviceBinding.SharpVec.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec (signedPoint)

set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 550000
set_option maxRecDepth 8192

structure Policy (L : ℕ) (Raw : Type) where
  admits : (Fin L → Raw) → BlsG1 → Bool
  encode : Raw → BLSScalar

structure Entry (L : ℕ) (Raw : Type) where
  issuer : BlsG1
  domain : Octets
  raw : Fin L → Raw
  input : Input L
  reply : Signature

variable {L N D : ℕ} {Raw : Type} (p : Config L N D) (x : BLSScalar)
    (policy : Policy L Raw) (m : Fin L → Raw) (pk : BlsG1)

def request : Option (Input L) :=
  if policy.admits m pk && decide (pk ≠ 0) then some (pk,policy.encode ∘ m) else none

def issue (e : BLSScalar) : Option (Entry L Raw) := do
  let u ← request policy m pk
  let σ ← sign p.bases x u e
  pure ⟨p.issuer,p.domain,m,u,σ⟩

theorem request_iff (u : Input L) :
    request policy m pk = some u ↔ policy.admits m pk = true ∧
      pk ≠ 0 ∧ u.1 = pk ∧ u.2 = policy.encode ∘ m := by
  rcases u with ⟨k,v⟩
  simp [request,and_assoc,eq_comm (a := k),eq_comm (a := v)]

def Logged (a : Entry L Raw) : Prop :=
  a.issuer = p.issuer ∧ a.domain = p.domain ∧ a.raw = m ∧
    policy.admits m pk = true ∧ pk ≠ 0 ∧ a.input.1 = pk ∧
    a.input.2 = policy.encode ∘ m ∧
    sign p.bases x a.input a.reply.2 = some a.reply ∧
    a.reply.1 ≠ 0 ∧ x + a.reply.2 ≠ 0 ∧
    (x + a.reply.2) • a.reply.1 = signedPoint p.bases a.input.1 a.input.2

theorem exact_entry (e : BLSScalar) {a : Entry L Raw}
    (ok : issue p x policy m pk e = some a) :
    a.reply.2 = e ∧ Logged p x policy m pk a := by
  unfold issue at ok
  cases h : request policy m pk with
  | none => simp [h] at ok
  | some u =>
    obtain ⟨admit,nz,point,encoded⟩ := (request_iff policy m pk u).mp h
    cases s : sign p.bases x u e with
    | none => simp [h,s] at ok
    | some σ =>
      simp [h,s] at ok
      subst a
      obtain ⟨eq,tag,den,sig⟩ := signed p.bases x u e s
      refine ⟨eq,rfl,rfl,rfl,admit,nz,point,encoded,?_,tag,den,sig⟩
      change sign p.bases x u σ.2 = some σ
      rw [eq,s]

theorem row (a : Entry L Raw) (ok : Logged p x policy m pk a) :
    policy.admits a.raw a.input.1 = true ∧ a.input.2 = policy.encode ∘ a.raw := by
  obtain ⟨_,_,raw,admit,_,point,encoded,_⟩ := ok
  rw [raw,point]
  exact ⟨admit,encoded⟩

variable (h : BLSScalar)

structure Admissible : Prop where
  admits : policy.admits m pk = true
  holder : h ≠ 0
  point : pk = h • p.bases.holderBase
  numerator : signedPoint p.bases pk (policy.encode ∘ m) ≠ 0
  lower : p.date.lo ≤ (selected p (policy.encode ∘ m)).val
  upper : (selected p (policy.encode ∘ m)).val ≤ p.date.hi

variable (setup : Setup p x) (ok : Admissible p policy m pk h)
include setup ok

theorem request_eq : request policy m pk = some (pk,policy.encode ∘ m) :=
  (request_iff _ _ _ _).mpr ⟨ok.admits,
    ne_of_eq_of_ne ok.point (smul_ne_zero ok.holder setup.holderBase),rfl,rfl⟩

theorem issue_iff (e : BLSScalar) :
    issue p x policy m pk e = none ↔ x + e = 0 := by
  have E := refused p.bases x (pk,policy.encode ∘ m) e
  rw [or_iff_left ok.numerator] at E
  cases s : sign p.bases x (pk,policy.encode ∘ m) e <;>
    simp [issue,request_eq p x policy m pk h setup ok,s,← E]

theorem ready_of_issue (e : BLSScalar) {a : Entry L Raw}
    (s : issue p x policy m pk e = some a) :
    a.input = (pk,policy.encode ∘ m) ∧ Ready p (credential h a.input a.reply) x := by
  obtain ⟨_,_,_,_,_,point,encoded,sig,_⟩ := (exact_entry p x policy m pk e s).2
  have eq : a.input = (pk,policy.encode ∘ m) := Prod.ext point encoded
  refine ⟨eq,setup,issued p.bases x a.input a.reply.2 h (point.trans ok.point) sig,
    ok.holder,?_,?_⟩
  · rw [eq]
    exact ok.lower
  · rw [eq]
    exact ok.upper

end DeviceBinding.SharpVec.Honest
