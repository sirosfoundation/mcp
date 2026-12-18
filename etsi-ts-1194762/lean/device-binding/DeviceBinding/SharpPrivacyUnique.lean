-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpPrivacyMotion
import DeviceBinding.SharpPrivacyContact

/-! Address-by-address uniqueness of the common three-scalar motion.
The holder and validity keys contain the blinded holder point. The DATE
key instead uses two first-message points at a single digit. This works
for any nonempty interval, including a one-digit representation. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

variable (p : Parameters) (d : Request) (n : PluginNonce) (hash : Digest)
    (cyclic : Function.Bijective (fun z : BLSScalar => z • p.pg.Y1))
    (w : Credential)

def roleTag : Address → Fin 3
  | .holder .. => 0
  | .validity .. => 1
  | .date .. => 2

local notation "Q" => Honest.queries p d n hash cyclic w

theorem query_tag (r : Honest.Draw d) (i : Fin 3) : roleTag (Q r i) = i := by
  fin_cases i <;> rfl

private theorem fixed_scalar {a b : BLSScalar} {g : BlsG1} (nz : g ≠ 0)
    (e : a • g = b • g) : a = b := by
  by_contra ne
  have h := smul_ne_zero (sub_ne_zero.mpr ne) nz
  rw [sub_smul,e,sub_self] at h
  exact h rfl

theorem shift_coordinate (nz : p.holderBase ≠ 0) (r : Honest.Draw d) (u v : Offset)
    (e : preparation p d n hash w (move d u r) = preparation p d n hash w (move d v r)) :
    u.2.1 = v.2.1 := by
  have A := congrArg (fun f => f.points.blinded) e
  change (w.holder + (r.t.shift + u.2.1)) • p.holderBase =
    (w.holder + (r.t.shift + v.2.1)) • p.holderBase at A
  exact add_left_cancel (add_left_cancel (fixed_scalar nz A))

theorem validity_coordinate (s : Public) (m : Mask) (z : Offset) :
    (representation s (m + validityOffset z)).2.2 =
      (representation s m).2.2 + z.2.2 • s.pg.Y1 := by
  rw [map_add,Prod.snd_add,Prod.snd_add]
  congr 1
  simp [representation,column,validityOffset,Fin.sum_univ_succ]

theorem date_coordinates (t : Tape d) (u v : Offset)
    (s s' : DateRangePortStatement) (a b : BLSScalar × BLSScalar)
    (E : portDateFirst d (DateRange.first (dateModel d p.pg s cyclic)
        (dateWitness d a) (t + dateOffset d u)) =
      portDateFirst d (DateRange.first (dateModel d p.pg s' cyclic)
        (dateWitness d b) (t + dateOffset d v))) :
    u.2 = v.2 := by
  let i : Fin d.digitCount := ⟨0,by rw [dateDigitCount]; exact Nat.zero_lt_succ _⟩
  let j := Fin.cast (dateDigitCount d) i
  have D := congrArg (fun r => r.digits i) E
  have A := congrArg (fun r => r.first i) E
  have B := congrArg (fun r => r.second i) E
  let c := DateRange.digitCommitments (dateModel d p.pg s cyclic)
    (dateWitness d a) (t + dateOffset d u).1 j
  let c' := DateRange.digitCommitments (dateModel d p.pg s' cyclic)
    (dateWitness d b) (t + dateOffset d v).1 j
  change c = c' at D
  change ((t.2 j).1 + 0) • p.pg.Y0 + ((t.2 j).2.1 + u.2.1) • p.pg.Y1 =
    ((t.2 j).1 + 0) • p.pg.Y0 + ((t.2 j).2.1 + v.2.1) • p.pg.Y1 at A
  change ((t.2 j).1 + 0) • c + ((t.2 j).2.2 + u.2.2) • p.pg.Y1 =
    ((t.2 j).1 + 0) • c' + ((t.2 j).2.2 + v.2.2) • p.pg.Y1 at B
  rw [D] at B
  exact Prod.ext (add_left_cancel (cyclic.injective (add_left_cancel A)))
    (add_left_cancel (cyclic.injective (add_left_cancel B)))

theorem offset_unique (nz : p.holderBase ≠ 0) (r : Honest.Draw d) (u v : Offset)
    {i j : Fin 3} (e : Q (move d u r) i = Q (move d v r) j) : u = v := by
  have indices := (query_tag p d n hash cyclic w _ i).symm.trans
    ((congrArg roleTag e).trans (query_tag p d n hash cyclic w _ j))
  subst j
  have first := same_rho p d n hash cyclic w e
  change r.rho + u.1 = r.rho + v.1 at first
  refine Prod.ext (add_left_cancel first) ?_
  fin_cases i
  · have H := Address.holder.inj e
    refine Prod.ext (shift_coordinate p d n hash w nz r u v H.1) ?_
    have f : (r.t.holderMask + u.2.2) • p.holderBase =
        (r.t.holderMask + v.2.2) • p.holderBase := H.2
    exact add_left_cancel (fixed_scalar nz f)
  · have H := Address.validity.inj e
    refine Prod.ext (shift_coordinate p d n hash w nz r u v H.1) ?_
    let F (z : Offset) := preparation p d n hash w (move d z r)
    have E : F u = F v := H.1
    have Z : representation (F u).statement (r.t.mask + validityOffset u) =
        representation (F v).statement (r.t.mask + validityOffset v) := H.2
    rw [E] at Z
    have T := congrArg (fun y => y.2.2) Z
    rw [validity_coordinate,validity_coordinate] at T
    exact cyclic.injective (add_left_cancel T)
  · exact date_coordinates p d cyclic r.tape u v _ _ _ _
      (d.payload_inj (Address.date.inj e)).2

end DeviceBinding.SharpDate.Privacy
