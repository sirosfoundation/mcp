-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpEligibilityRanges

/-! Each matching request invokes the ordinary one-show wallet with
its own public context, nonce and freshly sampled preparation. No tape
is shared between the two intervals and no failed draw is removed. -/

namespace DeviceBinding.SharpVec.Honest.Example.Ranges
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online OracleComp OracleSpec ENNReal
open SharpDate.Honest (fee)
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis) (q : Bool) (k : BLSScalarˣ)
    (hash : Digest 5 2 2) [DecidableEq (Address 5 2 2)] (initial : Table 5 2 2)
local notation "R" => profile b q
local notation "P" => Registration.parameters (profile b q) k
local notation "O" => Registration.parameters (registration b) k
local notation "M" => raw q
local notation "H" => point b q

/-- Hold fixed any successful signature from the original issuer. The
positive branch uses its actual opening on the second commitment. -/
theorem signed_show (n : PluginNonce) (e : BLSScalar) {a : Entry 5 BLSScalar}
    (issued : issue O k policy M H e = some a) :
    let w := credential (secret q) a.input a.reply
    (k : BLSScalar) + e ≠ 0 ∧ Logged P k policy M H a ∧
    Pr{let z ← threeRead P n hash (R).cyclic w initial}[Accepted P n hash k z] =
      (1 - fee) ^ 3 ∧
    ∃ r ∈ support (draws P),
      keep P w r.t r.rho = true ∧ opening P w r = (M 3,r.rho 1) ∧
      (prepared P n hash w r).params.date.context = (window q).context ∧
      (prepared P n hash w r).digest = hash P n (M ∘ layout.rev)
        (prepared P n hash w r).points.commitments ∧
      ∃ z ∈ support (readPacket P n hash (R).cyclic w initial r),
        Preserves initial z.2 ∧ Accepted P n hash k z ∧
        ∀ oracle, Extends z.2 oracle →
          z.1 = some (wallet P n hash (R).cyclic w r oracle) := by
  let w := credential (secret q) a.input a.reply
  have readyQ : Ready P w k := (ready_iff b q k q e issued).mpr rfl
  have signed := (exact_entry O k policy M H e issued).2
  have den : (k : BLSScalar) + e ≠ 0 := by
    intro bad
    exact Option.some_ne_none a (issued.symm.trans ((signing b q k q e).mpr bad))
  have law := wallet_exact P n hash (R).cyclic w k initial readyQ
  refine ⟨den,signed,law,?_⟩
  have pos := (positive 3)
  rw [← show Pr{let z ← threeRead P n hash (R).cyclic w initial}[Accepted P n hash k z] =
    (1 - fee) ^ 3 from law] at pos
  obtain ⟨z,hz,ok⟩ := (prEvent_pos_iff _ _).mp pos
  simp only [threeRead,mem_support_bind_iff] at hz
  obtain ⟨r,hr,hz⟩ := hz
  have go := (succeeds_iff P n hash (R).cyclic w k r initial readyQ hz).mp ok
  have value : w.value = M := signed.2.2.2.2.2.2.1
  obtain ⟨preserve,_,release⟩ := read_support P n hash (R).cyclic w r initial hz
  rw [ite_eq_left go] at release
  refine ⟨r,hr,go,?_,rfl,?_,z,hz,preserve,ok,release.2⟩
  · have eq : selected P w.value = M 3 := (coordinate b q k _).trans (congrFun value 3)
    exact Prod.ext eq (congrArg r.rho (contexts.2.2.2 q).1)
  · change hash P n (w.value ∘ layout.rev) _ = _
    exact congrArg (fun m => hash P n (m ∘ layout.rev)
      (prepared P n hash w r).points.commitments) value

variable (nonce : ProbComp PluginNonce)
local notation "T" => trial P hash (Registration.cyclic (profile b q)) k policy M H
  (secret q) nonce initial

/-- A new signing attempt followed by one matching request. The two
failure masses retain the difference between signing refusal and
a guard stop with the successful record already on the log. -/
theorem honest_rates :
    Pr{let z ← T}[Success P hash k policy M H z] = (1 - fee) ^ 4 ∧
    0 < Pr{let z ← T}[Success P hash k policy M H z] ∧
    Pr{let z ← T}[z.nonce = none ∧ z.log = [] ∧ z.result = (none,initial)] = fee ∧
    Pr{let z ← T}[z.nonce ≠ none ∧ z.log ≠ [] ∧ z.result = (none,initial)] =
      (1 - fee) * (1 - (1 - fee) ^ 3) := by
  have eligible := (admissible_iff b q k q).mpr rfl
  have key := (R).setup k
  have pass := success_exact P hash (R).cyclic k initial policy M H (secret q) nonce key eligible
  exact ⟨pass,lt_of_lt_of_eq (positive 4) pass.symm,
    refusal_exact P hash (R).cyclic k initial policy M H (secret q) nonce key eligible,
    abort_exact P hash (R).cyclic k initial policy M H (secret q) nonce key eligible⟩

end DeviceBinding.SharpVec.Honest.Example.Ranges
