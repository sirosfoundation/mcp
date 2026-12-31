import CredProofs.Applied.RoutePacket

/-! Only the third role is read anew. A disagreement is certified at an actual PM coefficient. -/
namespace CredProofs.Applied.RouteB
open Security.Concrete
open OracleComp ENNReal Schemes Primitives Model Schemes.Honest
open Scalars Registration NativePair Triad PublicScore Wiring
noncomputable section
variable {G K N D B F Sig X S T : Type} [AddCommGroup G] [Module Fr G]
  (s : Inputs K N D G B F Sig X) {q : Nat}
local notation "Addr" => Query K N D G F
local notation "New" => Submitted K N D G B
local notation "Old" => AnswerPacket.Packet (PublicDate.Request K N D G B) 2

theorem decodePM (k : K) (p t : New) (ok : Slots.beside (full s) k p 2 t) :
    Pseudonym.image s.g s.h s.scope s.z (Pseudonym.recover p.1.family.pm t.1.family.pm) =
      (p.1.header.commitments ∘ overlap.coefficients,p.1.family.nym) := by
  obtain ⟨j,w,y,⟨_,pm⟩,⟨_,pm'⟩,db⟩ := ok
  have hb : pmKey s.toSetup p.1.header p.1.family = pmKey s.toSetup t.1.header t.1.family :=
    Query.pm.inj j
  have eb := congrArg (fun z : PMKey K N D G => z.2.2.2) hb
  obtain ⟨C,e⟩ := Prod.mk.inj eb
  obtain ⟨nym,first⟩ := Prod.mk.inj e
  have same : Pseudonym.first s.g s.h s.scope s.z (p.1.header.commitments ∘ overlap.coefficients)
      p.1.family.nym p.1.family.pm = Pseudonym.first s.g s.h s.scope s.z
      (p.1.header.commitments ∘ overlap.coefficients) p.1.family.nym t.1.family.pm := by
    exact first.trans (by rw [← C,← nym])
  have diff : p.1.family.pm.1 ≠ t.1.family.pm.1 := by rw [pm.2.2,pm'.2.2]; exact db
  exact Security.Predicates.Polynomial.read _ _ _ _ _ _ _ _ same diff

/-- Two ordered openings of one public commitment. The disagreement and
the zero relation are both tested. No unknown log appears in this test. -/
def disagreement (p : New) (r : Evidence Sig X) : Prop :=
  ∃ m a ρ j, r.core = .inl (m,a,ρ) ∧
    let u := r.parts.coefficients j
    let v := inputs m ρ j
    let c := p.1.header.commitments (overlap.coefficients j)
    u ≠ v ∧ point s.toSetup u = c ∧ point s.toSetup v = c ∧ point s.toSetup (u-v) = 0

theorem reported (p : New) (r : Evidence Sig X) (h : disagreement s p r) :
    ∀ k log, localTest s k log p.1 r := by
  obtain ⟨m,a,ρ,j,eq,ne,left,right,zero⟩ := h
  intro _ _
  refine Or.inl ⟨m,a,ρ,eq,overlap.coefficients j,r.parts.coefficients j,[p.1.header.commitments (overlap.coefficients j)],
    p.1.header.commitments (overlap.coefficients j),?_,by simp,ne,left,right,zero⟩
  cases h' : r.parts.range with
  | inl pair =>
    rcases pair with ⟨v,u⟩
    simp only [entries,h',List.mem_cons,List.mem_ofFn]
    exact .inr ⟨j,rfl⟩
  | inr e =>
    simp only [entries,h',List.mem_ofFn]
    exact ⟨j,rfl⟩

theorem attach (k : K) (p : New) (v : Fin 3 → New) (m : Vector6)
    (old : (date s).explains k m (dropPM p)
      ((date s).extract (dropPM p) (fun i => dropPM (v i.castSucc))))
    (pm : Slots.beside (full s) k p 2 (v 2)) :
    (full s).explains k m p ((full s).extract p v) ∨ disagreement s p ((full s).extract p v) := by
  let r := (full s).extract p v
  obtain ⟨a,ρ,core,auth,discl,links,same⟩ := old
  have eq : r.core = .inl (m,a,ρ) := core
  have mapped : Pseudonym.image s.g s.h s.scope s.z r.parts.coefficients =
      (p.1.header.commitments ∘ overlap.coefficients,p.1.family.nym) := decodePM s k p _ pm
  by_cases e : r.parts.coefficients = inputs m ρ
  · have ny := congrArg Prod.snd mapped
    rw [e] at ny
    exact Or.inl ⟨a,ρ,eq,auth,discl,links,same,e,ny⟩
  · obtain ⟨j,ne⟩ := Function.ne_iff.mp e
    have l : point s.toSetup (r.parts.coefficients j) = p.1.header.commitments (overlap.coefficients j) :=
      congrFun (congrArg Prod.fst mapped) j
    have t : point s.toSetup (inputs m ρ j) = p.1.header.commitments (overlap.coefficients j) :=
      congrFun links (overlap.coefficients j)
    refine Or.inr ⟨m,a,ρ,j,eq,ne,l,t,?_⟩
    have samePoint := l.trans t.symm
    change point s.toSetup (r.parts.coefficients j - inputs m ρ j) = 0
    unfold point at *
    simp only [Prod.fst_sub,Prod.snd_sub,sub_smul,sub_add_sub_comm,samePoint,sub_self]

end
end CredProofs.Applied.RouteB
