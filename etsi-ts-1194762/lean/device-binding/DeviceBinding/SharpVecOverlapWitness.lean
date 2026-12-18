-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpVecOverlap
import DeviceBinding.SharpVecDriver

namespace DeviceBinding.SharpVec.Overlap
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.SharpVec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

open Socket.Credential
variable {L N D : ℕ} (p : Config L N D) (n : PluginNonce) (hash : Digest L N D)
    (other : DateRangePortConfig N) (o : Packet L N D) (s : Siblings L N)
    (a b : SharpDate.DateProof)
local notation "F" => front p n hash o.points o.disclosed
local notation "X" => both p n hash other
local notation "E" => core p n hash o s
local notation "V" => vector (Front.statement F) o.validity s.validity o.holder s.holder
local notation "R" => readings p n hash other o s a b
local notation "J" => p.layout.pos p.date.position
variable (x : BLSScalar) (words : Replay.Words)
    (w : Honest.Credential L) (rho : Fin N → BLSScalar)

def exactResult (m r : BLSScalar) : SharpDate.ReaderReuse.Result :=
  .inl ([(m,r)],(m.val,r))

theorem shared (ok : Replay.Accepted p n hash x (o,words))
    (pairs : Native p n hash o s)
    (got : Keyed.report p n hash o s = .credential w rho)
    (v : Keyed.Valid p n hash o s x w rho)
    (pair : (other.fs p.bases.pg).TranscriptPair (F).dateView a b)
    (second : other.extract p.bases.pg (F).dateView a b =
       exactResult (Honest.selected p w.value) (rho p.date.position))
    (common : other.position = p.date.position) :
    E = .inl V ∧ (X).JointWitness x o V R ∧
      ∀ i, R i = exactResult (Honest.selected p w.value) (rho p.date.position) := by
  obtain ⟨wire,bound,hc,hp⟩ :=
    component_holds p n hash other o s a b common x words ok pairs pair
  have result := Keyed.reported_core p n hash o s w rho got
  have hits (i : Fin 2) : R i = exactResult (Honest.selected p w.value) (rho p.date.position) :=
    two (fun (d : DateRangePortConfig N) y z =>
      d.extract p.bases.pg (F).dateView y z =
        exactResult (Honest.selected p w.value) (rho p.date.position))
      p.date other o.date s.date a b v.date second i
  refine ⟨result,?_,hits⟩
  rw [result] at hc
  apply (X).joint_of_aligned x o V R bound wire p.layout.unique hc _ (domains p n hash other o common _)
  have blind := v.blinding
  have act := v.actual
  subst rho
  subst w
  intro i
  let j := p.date.position
  let y := (V).values (p.layout.pos j)
  let r := (read o.validity s.validity).2.2.2.2.2 j
  have hit : R i = .inl ([(y,r)],(y.val,r)) := hits i
  have localH := hp i
  rw [hit] at localH
  refine ⟨_,_,hit,?_,?_,localH⟩
  · rw [same_wire p n hash other o common]
    simp [vector,List.getD,List.getElem?_ofFn,p.date.position.isLt,y,r,j]
    rfl
  · rw [same_wire p n hash other o common]
    simp [both,List.getElem?_ofFn,p.date.position.isLt,y,j]

/-- Supply the second proof by the actual DATE prover applied to
the recovered opening and the second range. Its two challenge words
are explicit. This does not claim that a fourth replay is available. -/
theorem extra (ok : Replay.Accepted p n hash x (o,words))
    (pairs : Native p n hash o s)
    (got : Keyed.report p n hash o s = .credential w rho)
    (v : Keyed.Valid p n hash o s x w rho)
    (common : other.position = p.date.position)
    (cyc : Function.Bijective (fun z : BLSScalar => z • p.bases.pg.Y1))
    (lo : other.lo ≤ (Honest.selected p w.value).val)
    (hi : (Honest.selected p w.value).val ≤ other.hi)
    (t : SharpDate.Tape other) (u z : FieldWord) (ne : scalarAnswer u ≠ scalarAnswer z) :
    let make := SharpDate.produce other p.bases.pg (F).dateView cyc
      (Honest.selected p w.value, rho p.date.position) t
    (other.fs p.bases.pg).TranscriptPair (F).dateView (make u) (make z) ∧
    E = .inl V ∧ (X).JointWitness x o V (readings p n hash other o s (make u) (make z)) ∧
    ∀ i, readings p n hash other o s (make u) (make z) i =
      exactResult (Honest.selected p w.value) (rho p.date.position) := by
  let op := (Honest.selected p w.value,rho p.date.position)
  have link : Opens p.bases.pg (F).dateView.commitment op :=
    (congrFun v.opens p.date.position).symm
  obtain ⟨h,read⟩ := SharpDate.honest_reader (Reuse.localDate other)
    p.bases.pg (F).dateView cyc op t u z ne link lo hi
  exact ⟨h,shared p n hash other o s _ _ x words w rho ok pairs got v h read common⟩

end DeviceBinding.SharpVec.Overlap
