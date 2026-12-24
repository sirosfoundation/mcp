import CredProofs.Security.Concrete.SharpCore

/-! App. D.E. One returned report, evaluated by the five actual registration tests. The public reporter has no access to the ledger or designated key. -/
namespace CredProofs.Security.Concrete.SharpAudit
open OracleComp ENNReal Schemes Primitives

open Concrete.Scalars Concrete.Registration Concrete.NativePair Schemes.Honest
noncomputable section
variable {G N D : Type} [AddCommGroup G] [Module Fr G]
open Concrete.SharpFrame
variable (s : Config G N D)
open Concrete.NativeRead Concrete.Wiring Schemes.Readers
open Concrete.SharpLinear
open Concrete.SharpCore

abbrev Row (G : Type) := G × Vector6

structure Evidence (G : Type) where
  core : Residuals.Core Fr G
  parts : Part

def output (p : Packet G N D) (e : Evidence G) : Residuals.Returned Fr G :=
  ⟨some e.core,entries p.header.commitments e.parts,extra e.parts⟩

def rowOK (x : Fr) (l : Row G) (p : Packet G N D) (e : Evidence G) : Prop :=
  ∃ a : Piece G, e.core = .inl a ∧ l = (a.holder • s.H,a.values) ∧
  authenticated s x p a ∧
  ∃ ρ, a.openings = openAt a.values ρ ∧ agrees s.toSetup p.family.nym a.values ρ e.parts

def won (x : Fr) (log : List (Row G)) (p : Packet G N D) (e : Evidence G) : Prop :=
  Alternatives.bundled (Residuals.tests s.U s.H (x • s.U) s.B s.Y s.g s.h x log (output p e))

theorem actual [DecidableEq G] (k : Frˣ) (log : List (Row G)) (p : Packet G N D)
    (e : Evidence G) :
    (sharp s.U s.H s.B s.Y s.g s.h).win k log (output p e) ↔ won s k.val log p e := by
  change won s k.val (log.map id) p e ↔ _
  rw [List.map_id]

theorem resolve (x : Fr) (log : List (Row G)) (p : Packet G N D) (e : Evidence G)
    (ok : holds s x p e.core)
    (family : good s.toSetup p.header.commitments p.family.nym e.parts) :
    (∃ l ∈ log, rowOK s x l p e) ∨ won s x log p e := by
  by_cases bad : won s x log p e
  · exact .inr bad
  cases eq : e.core with
  | inl a =>
    rw [eq] at ok
    change authenticated s x p a at ok
    obtain ⟨ρ,op,comm⟩ := ok.2.2.2.2
    have mem : (a.holder • s.H,a.values) ∈ log := by
      by_contra absent
      exact bad ⟨0,a,congrArg some eq,ok.1,ok.2.1,ok.2.2.1,absent⟩
    refine .inl ⟨_,mem,a,eq,rfl,ok,ρ,op,?_⟩
    rcases Wiring.check s.toSetup _ _ a.values ρ _ family comm with linked|clash|extra
    · exact linked
    · rw [← op] at clash
      obtain ⟨i,u,cs,d,mem',hit,diff,first,second,zero⟩ := clash
      exact (bad ⟨1,a,i,u,cs,d,congrArg some eq,mem',hit,diff,first,second,zero⟩).elim
    · exact (bad ⟨2,extra⟩).elim
  | inr z =>
    rw [eq] at ok
    cases z with
    | inl y => exact .inr ⟨3,y,congrArg some eq,ok⟩
    | inr r => exact .inr ⟨4,r.1,r.2,congrArg some eq,ok⟩

end

end CredProofs.Security.Concrete.SharpAudit
