-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.SharpEligibilityRanges
import DeviceBinding.SharpVecLog

/-! A credential report is tested against the native DATE reader. An
ineligible successful record cannot explain this packet, even when
the same log contains other records that can explain it. -/

namespace DeviceBinding.SharpVec.Honest.Example.Ranges
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Online Keyed
set_option exponentiation.threshold 1024
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

variable (b : SharpDate.Fixture.Basis) (q : Bool) (k : BLSScalarˣ)
local notation "R" => profile b q
local notation "P" => Registration.parameters (profile b q) k
local notation "O" => Registration.parameters (registration b) k

section Read
variable (n : PluginNonce) (hash : Digest 5 2 2) (o : Packet 5 2 2)
    (s : Siblings 5 2) (words : Replay.Words) (w : Credential 5) (rho : Fin 2 → BLSScalar)
local notation "F" => front P n hash o.points o.disclosed

/-- The selected opening returned by DATE is the one at slot 1 on
this signed vector. The actual extractor uses the current request. -/
theorem returned_date (ok : Replay.Accepted P n hash k (o,words)) (pairs : Native P n hash o s)
    (out : Keyed.report P n hash o s = .credential w rho) :
    Issued (P).bases w k ∧
    (P).date.extract (P).bases.pg (F).dateView o.date s.date =
      .inl ([(w.value 3,rho 1)],((w.value 3).val,rho 1)) ∧ Allows q w.value := by
  have checked : Valid P n hash o s k w rho :=
    (congrArg (Checked P n hash o s k) out).mp
      (report_checked P n hash o s k words ok pairs ((R).blinding_nonzero k))
  have date := checked.date
  have low := checked.lower
  have high := checked.upper
  rw [coordinate b q k] at date low high
  have pos : (P).date.position = 1 := (contexts.2.2.2 q).1
  rw [pos] at date
  exact ⟨checked.signed,date,low,high⟩

theorem excluded (ok : Replay.Accepted P n hash k (o,words)) (pairs : Native P n hash o s)
    (out : Keyed.report P n hash o s = .credential w rho) (log : Log 5 BLSScalar) (a : Entry 5 BLSScalar)
    (side : Bool) (raw_eq : a.raw = raw side) (wrong : q ≠ side) :
    ¬ Record P k policy log w a := by
  intro rec
  have good := (returned_date b q k n hash o s words w rho ok pairs out).2.2
  have eq : a.raw = w.value := rec.encoding
  rw [← eq,raw_eq] at good
  exact wrong ((allows_iff q side).mp good)

end Read

def NoEligible (log : Log 5 BLSScalar) : Prop := ∀ a ∈ log, ¬ Allows q a.raw

theorem no_support (log : Log 5 BLSScalar) (none : NoEligible q log) (o : Packet 5 2 2) :
    ¬ Supported P k policy log o := by
  rintro ⟨w,_,a,_,record,_,_,lo,hi⟩
  rw [coordinate b q k] at lo hi
  apply none a record.member
  rw [show a.raw = w.value from record.encoding]
  exact ⟨lo,hi⟩

theorem singleton (side : Bool) (wrong : q ≠ side) {a : Entry 5 BLSScalar}
    (m : a.raw = raw side) : NoEligible q [a] := by
  intro c hc
  rw [List.mem_singleton.mp hc,m,allows_iff]
  exact wrong

/-- The actual out-of-range signature remains a successful signing
response. With only this record, no packet has a logged explanation. -/
theorem singleton_issued (side : Bool) (wrong : q ≠ side)
    (e : BLSScalar) {a : Entry 5 BLSScalar}
    (issued : issue O k policy (raw side) (point b side) e = some a) :
    Logged P k policy (raw side) (point b side) a ∧
    ∀ o, ¬ Supported P k policy [a] o := by
  have row := (exact_entry O k policy (raw side) (point b side) e issued).2
  exact ⟨row,no_support b q k [a] (singleton q side wrong row.2.2.1)⟩

theorem alternative (n : PluginNonce) (hash : Digest 5 2 2)
    (log : Log 5 BLSScalar) (r : Replay.Saved 5 2 2)
    (logged : ∀ a ∈ log, Logged P k policy a.raw a.input.1 a)
    (none : NoEligible q log) (ok : Replay.Accepted P n hash k r.1)
    (found : Replay.Found P n hash r.1 r.2) : Wins P k log (submit P n hash r) := by
  have cut := classify P n hash k policy log r ((R).blinding_nonzero k) logged ok found
  exact cut.resolve_left fun delivery =>
    no_support b q k log none r.1.1 (supports P n hash k policy log r delivery)

end DeviceBinding.SharpVec.Honest.Example.Ranges
