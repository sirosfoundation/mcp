import Audit.Sanity.Support
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

namespace PairTest
abbrev Word := Fin 2
def o : Oracle Unit Word := ⟨inferInstance,ProbComp.uniformFin 1⟩
def first : Phase Unit Word Unit Unit Unit := ⟨(),(),fun _ => none,[()]⟩
def r : Replay Unit Word o where
  Issuer := Unit
  State := Unit
  Row := Unit
  Nonce := Unit
  Tape := Unit
  Packet := Unit
  Local := Unit
  Evidence := Unit
  M := 1
  q := 0
  first := pure first
  issued _ _ := True
  fresh := pure ()
  coins _ _ _ := pure ()
  ask _ _ _ _ _ _ := none
  submit _ _ _ _ _ := ()
  address _ _ := ()
  announced _ _ := ()
  transcript _ _ := ()
  binds _ _ _ := True
  structureOK _ _ _ := True
  verify _ _ _ _ := True
  compatible _ a b := a ≠ b
  explains _ _ _ _ := True
def ctx : r.Context := (first,(),())
def budget : Replay.Budget := ⟨0,1,1,1⟩
def swap (i : Word) : Word := if i=0 then 1 else 0
def other (i : Word) : Law (List Word) := pure [swap i]
def emptyOrder (_ : Word) : Law (List Word) := pure []
def e : r.Reader where
  Part _ := Unit
  localRead _ _ _ _ _ := some ()
  assemble _ _ _ parts := parts (0 : Fin 1)
  issuerEvent _ := False
  localEvent _ := False
instance : Fintype r.Nonce := inferInstanceAs (Fintype Unit)
theorem order : Replay.randomOrder other := by
  intro w
  have two : ∀ i : Word, i = swap w ↔ i ≠ w := by
    intro i; fin_cases i <;> fin_cases w <;> decide
  constructor
  · intro l
    constructor
    · intro h
      have he := OracleComp.eq_of_mem_support_pure [swap w] (y := l) h
      subst l
      exact ⟨by simp,fun i => (List.mem_singleton).trans (two i)⟩
    · rintro ⟨nd,full⟩
      have uniq : ∀ i, i ∈ l ↔ i = swap w := fun i => (full i).trans (two i).symm
      cases l with
      | nil => exact False.elim (List.not_mem_nil ((uniq (swap w)).mpr rfl))
      | cons a t =>
        have eq := (uniq a).mp (List.mem_cons_self ..)
        subst a
        cases t with
        | nil => simp [other,possible]
        | cons b tail =>
          have he := (uniq b).mp (by simp)
          subst b
          simp at nd
  · intro l m hl hm
    cases (OracleComp.eq_of_mem_support_pure [swap w] (y := l) hl)
    cases (OracleComp.eq_of_mem_support_pure [swap w] (y := m) hm)
    rfl
theorem layout : r.layout budget := by
  refine ⟨⟨by decide,?_⟩,by decide,?_,?_,?_,?_,?_,fun _ _ h => h rfl,fun _ _ _ _ => rfl⟩
  · intro w
    change probability (ProbComp.uniformFin 1) (· = w) = _
    unfold probability
    rw [ProbComp.prEvent_uniformFin]
    simp [Finset.filter_eq']
    norm_num
  · intro n
    classical
    change probability (pure ()) (· = (n : Unit)) = ((Fintype.card Unit : Cost))⁻¹
    simp
    rfl
  · intro z hz
    cases (OracleComp.eq_of_mem_support_pure first (y := z) hz)
    exact ⟨⟨[],le_rfl,fun _ h => by contradiction⟩,fun _ _ => trivial⟩
  · exact fun _ => ⟨[()],le_rfl,fun _ _ => List.mem_singleton_self _⟩
  · exact fun _ => ⟨[(0 : Fin 1)],le_rfl,fun i _ =>
      List.mem_singleton.mpr (Subsingleton.elim (α := Fin 1) i 0)⟩
  · exact fun _ w => ⟨[w],le_rfl,fun _ h => List.mem_singleton.mpr (not_not.mp h).symm⟩

theorem faithful : r.faithful := by
  intro x hx words
  cases (OracleComp.eq_of_mem_support_pure ctx (y := x) hx)
  refine ⟨⟨Set.toFinite _,fun _ _ h => by contradiction⟩,?_,?_,?_⟩
  · intro i; change Fin 1 at i; fin_cases i; rfl
  · intro a j _ _
    change Fin 1 at j; fin_cases j; rfl
  · intro j v _
    change Fin 1 at j; fin_cases j; rfl
-- POS Lem.replyTape
example : instance% (fun h : Lem.replyTape => h r) := ⟨fun _ _ => Set.toFinite _,faithful⟩

theorem resolves (sh : Word → Law (List Word)) : r.resolves e sh := by
  intro z hz _ pa
  have firstEq : z.1.1 = ctx := by
    unfold possible Replay.trials at hz
    obtain ⟨x,hx,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases (OracleComp.eq_of_mem_support_pure ctx (y := x) hx)
    obtain ⟨w,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨t,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases (OracleComp.eq_of_mem_support_pure _ (y := z) hz)
    rfl
  obtain ⟨y,hy,_,_,_,_,u,v,hu,hv,_⟩ := pa (0 : Fin 1)
  left
  refine ⟨(),?_,?_⟩
  · change ((z.1.2.2.2 ()).bind fun _ => ((z.2 (0 : Fin 1)).1).bind fun p =>
      (p.2.2 ()).bind fun _ => some ()) = some ()
    change z.1.2.2.2 () = some u at hu
    change y.2.2 () = some v at hv
    rw [hu,hy]
    simp only [Option.bind_some]
    rw [hv]
    rfl
  · unfold Replay.explainsOriginal
    rw [firstEq]
    exact ⟨(),List.mem_singleton_self _,trivial⟩
-- POS Th.replay
example : premises% (fun h : Th.replay => h r budget other e) :=
  ⟨layout,faithful,order,resolves other,trivial⟩

theorem emptyMiss : r.miss e emptyOrder = 1 := by
  apply (OracleComp.prEvent_eq_one_iff _ _).2
  intro z hz
  unfold Replay.trials at hz
  obtain ⟨x,hx,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  cases (OracleComp.eq_of_mem_support_pure ctx (y := x) hx)
  obtain ⟨w,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have empty (i : Fin r.M) : r.find emptyOrder ctx w i = pure (none,0) := by
    unfold Replay.find
    dsimp only
    split
    · rfl
    split
    · rfl
    split <;> rfl
  rw [funext empty] at hz
  obtain ⟨t,ht,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  cases (OracleComp.eq_of_mem_support_pure _ (y := z) hz)
  have he := OracleComp.eq_of_mem_support_pure
    (Fin.cases (motive := fun _ : Fin 1 => r.Attempt) (none,0) fun i => Fin.elim0 i) (y := t) ht
  cases he
  refine ⟨⟨trivial,?_⟩,?_⟩
  · intro i
    change Fin 1 at i
    fin_cases i
    exact ⟨trivial,_,rfl,trivial⟩
  · rintro ⟨_,bad,_⟩
    change (none : Option Unit) = some _ at bad
    contradiction

-- NEG Th.replay
example : drop% 3 (fun h : Th.replay => h r budget emptyOrder e) := by
  refine ⟨layout,faithful,?_,resolves emptyOrder,?_⟩
  · intro he
    have hz := ((he 0).1 []).mp (by simp [emptyOrder,possible])
    exact (List.not_mem_nil (a := (1 : Word))) ((hz.2 1).mpr (by decide))
  · intro h
    have lo := h.2.2.1
    rw [emptyMiss,never _ e.issuerEvent (fun _ x => x),never _ e.localEvent (fun _ x => x)] at lo
    change (1 : Cost) ≤ (0 : Cost) / (Fintype.card Unit : Cost) + (1 : Cost) *
      (1 / (Fintype.card (Fin 2) : Cost)) + 0 + 0 at lo
    norm_num at lo
-- Extra non-vacuity check on an actual centre and a different compatible reply.
def tape (a : Word) : r.Words := fun _ => a
example : r.accepts ctx (r.run ctx (tape 0)) ∧
    r.partner ctx (r.run ctx (tape 0)) (0 : Fin 1) (r.run ctx (tape 1)) ∧
    possible (other 0) [1] ∧
    r.find other ctx (tape 0) (0 : Fin 1) = pure (some (r.run ctx (tape 1)),1) := by
  have hc : ∀ a, r.checked ctx (r.run ctx (tape a)) (0 : Fin 1) :=
    fun a => ⟨trivial,a,rfl,trivial⟩
  have ha : r.accepts ctx (r.run ctx (tape 0)) :=
    ⟨trivial,fun i => by change Fin 1 at i; fin_cases i; exact hc 0⟩
  have hl (a : Word) : r.location (r.run ctx (tape a)) (0 : Fin 1) = some (0 : Fin 1) := by
    unfold Replay.location
    change List.find? _ [0] = some (0 : Fin 1)
    apply List.find?_cons_of_pos
    exact @decide_eq_true _ (@Option.instDecidableEq Unit (fun a b => Classical.propDecidable (a=b)) _ _) rfl
  have he : Function.update (tape 0) (0 : Fin 1) 1 = tape 1 := by
    funext j
    change Fin 1 at j; fin_cases j; rfl
  refine ⟨ha,⟨hc 0,hc 1,rfl,rfl,0,1,rfl,rfl,show (0 : Word) ≠ 1 by decide⟩,?_,?_⟩
  · have hs : possible (pure [1]) ([1] : List Word) := by simp [possible]
    exact hs
  · have ht : ctx.1.table (r.address (r.run ctx (tape 0)).1 (0 : Fin 1)) = none := rfl
    have comp : r.compatible (0 : Fin 1) 0 1 := show (0 : Word) ≠ 1 by decide
    unfold Replay.find
    dsimp only
    rw [ite_eq_right (not_not.mpr ha), ite_eq_right (not_not.mpr ht), hl]
    change (pure (r.search ctx (tape 0) (0 : Fin 1) (0 : Fin 1) [1]) : Law r.Attempt) = _
    rw [Replay.search.eq_2 (r := r) ctx (tape 0) (0 : Fin 1) (0 : Fin 1) (1 : Word) []]
    dsimp only
    rw [he]
    split
    · split
      · rfl
      · rename_i hn; exact False.elim (hn comp)
    · rename_i hn
      exact False.elim (hn ⟨hl 1,hc 1⟩)
end PairTest
end Sanity
