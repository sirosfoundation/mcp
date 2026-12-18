-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyExact

/-! A legal one-digit DATE interval, with one specific old DATE query.
The digit commitment is forced to be C. The other two points can
take arbitrary values by translating independent mask coordinates.
The calculation concerns the typed logical query only. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Trial Table Setup Admissible)

namespace OneDigit

variable (p : Parameters) (scope : ScalarPluginContext)
    (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)

def request : Request := ⟨scope,0,0,1,by decide,by decide⟩
local notation "D" => request scope

theorem last : Socket.BbsDate.Profile.intervalLast (dateWidth D) = 0 := by
  change Nat.size 1 - 1 = 0
  exact Nat.sub_eq_zero_of_le (Nat.size_le.mpr (by decide : 1 < 2 ^ 1))

theorem digits : (D).digitCount = 1 := by rw [dateDigitCount,last]

def statement (c : BlsG1) : DateRangePortStatement := ⟨c,hash p D n c,n⟩

def row (c a b : BlsG1) : Address :=
  .date ((D).payload (statement p scope n hash c) ⟨fun _ => c,fun _ => a,fun _ => b⟩)

theorem one_sum (g : DateRange.Digits (Socket.BbsDate.Profile.intervalLast (dateWidth D)) BlsG1)
    (i : Fin ((Socket.BbsDate.Profile.intervalLast (dateWidth D)) + 1)) :
    DateRange.weighted (Socket.BbsDate.Profile.intervalBases BLSScalar (dateWidth D)) g =
      g i := by
  let q := Socket.BbsDate.Profile.intervalLast (dateWidth D)
  have one (j k : Fin (q + 1)) : j = k := by
    have hq : q = 0 := last scope
    exact Fin.ext (by omega)
  rw [DateRange.weighted,Finset.sum_eq_single i]
  · have wt : Socket.BbsDate.Profile.intervalBases BLSScalar (dateWidth D) i = 1 := by
      rw [one i (Fin.last q), Socket.BbsDate.Profile.intervalBases]
      change ((Socket.BbsDate.Profile.intervalWeights (dateWidth D)
        (Fin.last (Socket.BbsDate.Profile.intervalLast (dateWidth D))) : ℕ) : BLSScalar) = 1
      rw [Socket.BbsDate.Profile.intervalWeight_last,Socket.BbsDate.Profile.intervalLastWeight,
        last]
      exact Nat.cast_one
    rw [wt,one_smul]
  · exact fun j _ h => (h (one j i)).elim
  · exact fun h => (h (Finset.mem_univ _)).elim

theorem fixed_digit (s : DateRangePortStatement) (rho : BLSScalar)
    (opens : Opens p.pg s.commitment (w.value,rho))
    (bit : w.value.val ≤ 1) (t : Tape D) (i : Fin ((D).digitCount)) :
    let m := dateModel D p.pg s cyclic
    let u := dateWitness D (w.value,rho)
    (portDateFirst D (DateRange.first m u t)).digits i = s.commitment := by
  let m := dateModel D p.pg s cyclic
  let u := dateWitness D (w.value,rho)
  have related := dateWitness_related D p.pg s cyclic (w.value,rho) opens (Nat.zero_le _) bit
  have E := DateRange.weighted_digitCommitments m u related t.1
  refine (one_sum scope (DateRange.digitCommitments m u t.1)
    (Fin.cast (dateDigitCount D) i)).symm.trans (E.trans ?_)
  change s.commitment - ((0 : ℕ) : BLSScalar) • p.pg.Y0 = s.commitment
  rw [Nat.cast_zero,zero_smul,sub_zero]

/-- Three independent translations suffice. Leave the holder shift
as drawn, so its genuine rejection probability can be accounted for. -/
def moveDate (z : Offset) (r : Honest.Draw D) : Honest.Draw D :=
  ⟨r.t,r.rho + z.1,r.tape + dateOffset D z⟩

local notation "Q" => Honest.queries p D n hash cyclic w

theorem target (c a b : BlsG1) (bit : w.value.val ≤ 1) (r : Honest.Draw D) :
    ∃ z, Q (moveDate scope z r) 2 = row p scope n hash c a b := by
  let i : Fin (D).digitCount := ⟨0,by rw [digits]; decide⟩
  let j := Fin.cast (dateDigitCount D) i
  let α := (r.tape.2 j).1
  obtain ⟨rho,hr⟩ := cyclic.surjective (c - w.value • p.pg.Y0)
  obtain ⟨u,hu⟩ := cyclic.surjective (a - α • p.pg.Y0)
  obtain ⟨v,hv⟩ := cyclic.surjective (b - α • c)
  let z : Offset := (rho - r.rho,u - (r.tape.2 j).2.1,v - (r.tape.2 j).2.2)
  let t := moveDate scope z r
  let s := statement p scope n hash c
  have point : w.value • p.pg.Y0 + t.rho • p.pg.Y1 = c := by
    change w.value • p.pg.Y0 + (r.rho + (rho - r.rho)) • p.pg.Y1 = c
    change rho • p.pg.Y1 = _ at hr
    rw [add_sub_cancel,hr,add_sub_cancel]
  let m := dateModel D p.pg s cyclic
  let w' := dateWitness D (w.value,t.rho)
  let f := portDateFirst D (DateRange.first m w' t.tape)
  have digit (k) : f.digits k = c :=
    fixed_digit p scope cyclic w s t.rho point.symm bit t.tape k
  have A : f.first i = a := by
    change (α + 0) • p.pg.Y0 +
      ((r.tape.2 j).2.1 + (u - (r.tape.2 j).2.1)) • p.pg.Y1 = a
    change u • p.pg.Y1 = _ at hu
    rw [add_zero,add_sub_cancel,hu,add_sub_cancel]
  have B : f.second i = b := by
    change (α + 0) • f.digits i +
      ((r.tape.2 j).2.2 + (v - (r.tape.2 j).2.2)) • p.pg.Y1 = b
    change v • p.pg.Y1 = _ at hv
    rw [digit,add_zero,add_sub_cancel,hv,add_sub_cancel]
  have same (k : Fin (D).digitCount) : k = i := by
    have : k.val < 1 := lt_of_lt_of_eq k.isLt (digits scope)
    apply Fin.ext
    change k.val = 0
    omega
  have complete : f = ⟨fun _ => c,fun _ => a,fun _ => b⟩ :=
    by
      have aa : f.first = fun _ => a := funext (fun k => by rw [same k,A])
      have bb : f.second = fun _ => b := funext (fun k => by rw [same k,B])
      change DateRangePortFirst.mk f.digits f.first f.second = _
      rw [funext digit,aa,bb]
  refine ⟨z,?_⟩
  change Address.date (dateKey D p.pg
    (statement p scope n hash (w.value • p.pg.Y0 + t.rho • p.pg.Y1))
    cyclic (w.value,t.rho) t.tape) = _
  rw [point]
  exact congrArg (fun first => Address.date ((D).payload s first)) complete

end OneDigit

end DeviceBinding.SharpDate.Privacy
