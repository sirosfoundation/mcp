-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestWallet

/-! Completeness against every initial table. On a release the three
verifier lookups are present, and every total extension of that table
reproduces the actual packet. On an abort no challenge cell is touched. -/

namespace DeviceBinding.SharpDate.Honest
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential.BbsSharp OracleComp OracleSpec
open PSDate.Config (step_data)

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun r : BLSScalar => r • p.pg.Y1))
    (w : Credential) (x : BLSScalar) (r : Draw d)

structure Ready : Prop where
  issued : Issued p w x
  issuer : x ≠ 0
  holder : w.holder ≠ 0
  lower : d.lo ≤ w.value.val
  upper : w.value.val ≤ d.hi

theorem eligible (ok : Ready p d w x) (go : keep p w r.t r.rho = true) :
    Eligible p d w r.t r.rho x := by
  obtain ⟨hb,hc⟩ := of_decide_eq_true go
  refine ⟨ok.issued,ok.issuer,ok.holder,?_,hc,ok.lower,ok.upper⟩
  intro h
  exact hb (by rw [h,zero_smul])

def readQueries (o : Packet) : Fin 3 → Address :=
  let f := front p d n hash o.points
  ![.holder f (holderFirst f.statement o.holder),
    .validity f (firstMessage f.statement o.validity),
    .date (readKey d p.pg f.dateView o.date)]

local notation "Q" => queries p d n hash cyclic w r
local notation "A" => answer p d n hash cyclic w r
local notation "W" => fun H => wallet p d n hash H cyclic w r.t r.rho r.tape

theorem replay (H : Address → FieldWord) :
    readQueries p d n hash ((W) H) = Q := by
  obtain ⟨ha,hb,hc⟩ := readback p d n hash H cyclic w r.t r.rho r.tape
  funext i
  fin_cases i
  · exact congrArg (Address.holder (front p d n hash (walletPoints p n w r.t r.rho))) ha
  · exact congrArg (Address.validity (front p d n hash (walletPoints p n w r.t r.rho))) hb
  · exact congrArg Address.date hc

def Extends (final : Table) (H : Address → FieldWord) : Prop :=
  ∀ j a, final j = some a → H j = a

def total (final : Table) (j : Address) : FieldWord := (final j).getD 0

theorem total_extends (final : Table) : Extends final (total final) := by
  intro j a h
  simp only [total,h,Option.getD_some]

def Accepted (z : Result) : Prop :=
  ∃ o, z.1 = some o ∧
    (∀ i, ∃ a, z.2 (readQueries p d n hash o i) = some a) ∧
    ∀ H, Extends z.2 H → verify p d n hash H x o = true

def Preserves (start final : Table) : Prop :=
  ∀ j a, start j = some a → final j = some a

variable [DecidableEq Address] (start : Table)

theorem read_support {z : Result}
    (hz : z ∈ support (readPacket p d n hash cyclic w start r)) :
    Preserves start z.2 ∧
    (∀ j, j ≠ Q 0 → j ≠ Q 1 → j ≠ Q 2 → z.2 j = start j) ∧
    (if keep p w r.t r.rho then
      (∀ i, ∃ a, z.2 (Q i) = some a) ∧
      ∀ H, Extends z.2 H → z.1 = some ((W) H)
    else z = (none,start)) := by
  unfold readPacket at hz
  split at hz
  · rename_i h
    rw [ite_eq_left h]
    simp only [mem_support_bind_iff,support_pure,Set.mem_singleton_iff] at hz
    obtain ⟨⟨a,u⟩,ha,⟨b,v⟩,hb,⟨c,y⟩,hc,rfl⟩ := hz
    obtain ⟨ac,hac,hau⟩ := step_data _ _ ha
    obtain ⟨bc,hbc,hbu⟩ := step_data _ _ hb
    obtain ⟨cc,hcc,hcu⟩ := step_data _ _ hc
    have q₀ : y (Q 0) = some a := hcc _ _ (hbc _ _ ac)
    have q₁ : y (Q 1) = some b := hcc _ _ bc
    refine ⟨fun j t ht => hcc j t (hbc j t (hac j t ht)),
      fun j hn hm hk => (hcu j hk).trans ((hbu j hm).trans (hau j hn)),?_,?_⟩
    · intro i
      fin_cases i
      · exact ⟨a,q₀⟩
      · exact ⟨b,q₁⟩
      · exact ⟨c,cc⟩
    · intro H hh
      change some (A a b c) = some (wallet p d n hash H cyclic w r.t r.rho r.tape)
      rw [← answer_wallet p d n hash cyclic w r H,hh _ _ q₀,hh _ _ q₁,hh _ _ cc]
  · rename_i h
    rw [support_pure,Set.mem_singleton_iff] at hz
    rw [ite_eq_right h,hz]
    exact ⟨fun _ _ ha => ha,fun _ _ _ _ => rfl,rfl⟩

theorem succeeds_iff (ok : Ready p d w x) {z : Result}
    (hz : z ∈ support (readPacket p d n hash cyclic w start r)) :
    Accepted p d n hash x z ↔ keep p w r.t r.rho = true := by
  have act := (read_support p d n hash cyclic w r start hz).2.2
  split at act
  · rename_i h
    obtain ⟨cached,out⟩ := act
    refine ⟨fun _ => h,fun _ => ⟨_,out _ (total_extends z.2),?_,?_⟩⟩
    · rw [replay p d n hash cyclic w r]
      exact cached
    · intro H hh
      have eq := Option.some.inj ((out _ (total_extends z.2)).symm.trans (out H hh))
      rw [eq]
      exact complete p d n hash H cyclic w r.t r.rho r.tape x (eligible p d w x r ok h)
  · rename_i h
    rw [act]
    exact ⟨fun ⟨o,ho,_⟩ => False.elim (Option.some_ne_none o ho.symm),fun g => (h g).elim⟩

end DeviceBinding.SharpDate.Honest
