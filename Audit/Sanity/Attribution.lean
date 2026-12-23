import Audit.Sanity.PairTest
open CredProofs.Schemes
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

namespace Multi
variable (n : Nat)

def o : Oracle (Fin 3) (Fin (n+1)) := ⟨inferInstance,ProbComp.uniformFin n⟩
def first : Phase (Fin 3) (Fin (n+1)) Unit Unit Unit := ⟨(),(),fun _ => none,[()]⟩
def r : Replay (Fin 3) (Fin (n+1)) (o n) where
  Issuer := Unit
  State := Unit
  Row := Unit
  Nonce := Unit
  Tape := Unit
  Packet := Unit
  Local := Unit
  Evidence := Unit
  M := 3
  q := 0
  first := pure (first n)
  issued _ _ := True
  fresh := pure ()
  coins _ _ _ := pure ()
  ask _ _ _ _ _ _ := none
  submit _ _ _ _ _ := ()
  address _ i := i
  announced _ _ := ()
  transcript _ _ := ()
  binds _ _ _ := True
  structureOK _ _ _ := True
  verify _ _ _ _ := True
  compatible _ a b := a ≠ b
  explains _ _ _ _ := True


def ctx : (r n).Context := (first n,(),())
def budget : Replay.Budget := ⟨0,3,1,1⟩
def e : (r n).Reader where
  Part _ := Unit
  localRead _ _ _ _ _ := some ()
  assemble _ _ _ parts := parts (0 : Fin 3)
  issuerEvent _ := False
  localEvent _ := False
instance : Fintype (r n).Nonce := inferInstanceAs (Fintype Unit)
theorem layout : (r n).layout budget := by
  refine ⟨⟨by simp,?_⟩,by change 0 < Fintype.card Unit; decide,?_,?_,?_,?_,?_,fun _ _ h => h rfl,fun _ _ _ _ => rfl⟩
  · intro w
    change probability (ProbComp.uniformFin n) (· = w) = _
    unfold probability
    rw [ProbComp.prEvent_uniformFin]
    simp [Finset.filter_eq']
  · intro n
    classical
    change probability (pure ()) (· = (n : Unit)) = ((Fintype.card Unit : Cost))⁻¹
    simp
    rfl
  · intro z hz
    cases (OracleComp.eq_of_mem_support_pure (first n) (y := z) hz)
    exact ⟨⟨[],le_rfl,fun _ h => by contradiction⟩,fun _ _ => trivial⟩
  · exact fun _ => ⟨[()],by change 1 ≤ 3; decide,fun _ _ => List.mem_singleton_self _⟩
  · exact fun a => ⟨[a],le_rfl,fun _ ⟨_,h⟩ => List.mem_singleton.mpr h⟩
  · exact fun _ w => ⟨[w],le_rfl,fun _ h => List.mem_singleton.mpr (not_not.mp h).symm⟩

theorem faithful : (r n).faithful := by
  intro x hx words
  cases (OracleComp.eq_of_mem_support_pure (ctx n) (y := x) hx)
  refine ⟨⟨Set.toFinite _,fun _ _ h => by contradiction⟩,?_,?_,?_⟩
  · intro i; change Fin 3 at i; fin_cases i <;> rfl
  · intro a j _ hh
    change Fin 3 at j
    have eq : a = j := by
      have h := hh.1
      have he : ((r n).run (ctx n) words).2.1 j = some j := by fin_cases j <;> rfl
      rw [he] at h
      exact (Option.some.inj h).symm
    subst a; fin_cases j <;> rfl
  · intro j v _
    change Fin 3 at j; fin_cases j <;> rfl
theorem resolves (sh : (Fin (n+1)) → Law (List (Fin (n+1)))) : (r n).resolves (e n) sh := by
  intro z hz _ pa
  have firstEq : z.1.1 = ctx n := by
    unfold possible Replay.trials at hz
    obtain ⟨x,hx,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases (OracleComp.eq_of_mem_support_pure (ctx n) (y := x) hx)
    obtain ⟨w,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨t,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases (OracleComp.eq_of_mem_support_pure _ (y := z) hz)
    rfl

  obtain ⟨y,hy,_,_,_,_,u,v,hu,hv,_⟩ := pa (0 : Fin 3)
  left
  refine ⟨(),?_,?_⟩
  · change ((z.1.2.2.2 0).bind fun _ => ((z.2 (0 : Fin 3)).1).bind fun p =>
      (p.2.2 0).bind fun _ => some ()) = some ()
    change z.1.2.2.2 0 = some u at hu
    change y.2.2 0 = some v at hv
    rw [hu,hy]
    simp only [Option.bind_some]
    rw [hv]
    rfl
  · unfold Replay.explainsOriginal
    rw [firstEq]
    exact ⟨(),List.mem_singleton_self _,trivial⟩

def b : Counts := ⟨1,0,0,0,0,0⟩
def svc : Service (o n) :=
  ⟨1,Unit,Unit,Unit,Unit,Unit,Unit,fun _ => pure ((),()),fun _ => true,
   fun _ => pure (some ()),fun _ _ _ _ t => pure ((),t)⟩
def before : Installation (r n) where
  Key := Unit
  Aux := Unit
  Bare := Unit
  Out := Unit
  keys := pure ()
  publish := id
  base := svc n
  admission _ _ := true
  issue _ _ := pure (some ())
  showAt _ _ _ _ _ t := pure ((),t)
  row := id
  depth := 1
  plan _ := pure (.inr (.direct (),fun _ => pure ()))
  halted := ()
  nonce := id
  strip := id
  released := some
  auxiliary _ := pure (some ())
  publicAux _ := ()
  oldest _ := none
  ready _ _ := pure true
  notice _ _ _ _ t := pure ((),t)
  count _ _ _ _ := 0
  checkCount _ _ := 0
  report _ _ _ _ := none
  candidate _ := none
  win _ _ _ := False
  provider := pure ⟨(),1,0,[()],none⟩

def x (sh : (Fin (n+1)) → Law (List (Fin (n+1)))) : Installation (r n) :=
  {before n with provider := (before n).switched Profile.ps b sh}

instance (sh : (Fin (n+1)) → Law (List (Fin (n+1)))) : Fintype (x n sh).Key := inferInstanceAs (Fintype Unit)

variable (sh : (Fin (n+1)) → Law (List (Fin (n+1))))
theorem uniformKey : uniform (x n sh).keys := by
  intro k
  change probability (pure ()) (· = (k : Unit)) = ((Fintype.card Unit : Cost)⁻¹)
  classical
  simp
  rfl

theorem policy : (x n sh).policy Profile.ps b :=
  ⟨law _,fun _ _ _ _ _ _ => trivial⟩

theorem supply : (x n sh).supply Profile.ps 3 :=
  fun _ _ => ⟨(fun h => by cases h),fun _ => ⟨rfl,rfl⟩⟩

theorem shows : (x n sh).shows Profile.ps b 3 := by
  intro k _
  refine ⟨?_,fun _ _ _ _ _ _ => Nat.zero_le _,?_⟩
  · intro _ _ _ _ _ _ _ _ t _ out ho
    cases (OracleComp.eq_of_mem_support_pure ((),t) (y := out) ho)
    exact ⟨⟨Set.toFinite _,fun _ _ h => h⟩,[],Nat.zero_le _,fun i h hh => by
      change (t i).isSome = true at hh
      rw [h] at hh
      contradiction⟩
  · intro a _
    refine ⟨fun _ _ => ⟨pure (),law _,le_of_eq (dd _)⟩,?_⟩
    intro _ _ _ _ _ _ _ _ _ _
    exact (le_of_eq (dd _)).trans zero_le

theorem survives : (x n sh).survives Profile.ps b (e n) sh :=
  ⟨(fun h => by cases h),fun _ _ _ _ _ _ h => False.elim h⟩

theorem reporter : (x n sh).reporter Profile.ps b sh :=
  ⟨rfl,fun _ _ => ⟨Fin.elim0,fun j => Fin.elim0 j⟩⟩

-- POS Recovery.entries
example : premises% (fun h : Recovery.entries =>
    h (r 1) false true 0 0 1 PairTest.other (e 1)) :=
  ⟨rfl,rfl,layout 1,faithful 1,PairTest.order,resolves 1 _,trivial⟩

-- POS Prop.afterShows
example : premises% (fun h : Prop.afterShows =>
    h (r 1) Profile.ps b 3 1 PairTest.other (e 1) (x 1 PairTest.other)) :=
  ⟨by decide,uniformKey 1 _,policy 1 _,supply 1 _,shows 1 _,rfl,rfl,
    fun _ => layout 1,faithful 1,PairTest.order,resolves 1 _,survives 1 _,reporter 1 _,trivial⟩
def empty (_ : Fin 4) : Law (List (Fin 4)) := pure []

theorem emptyMiss : (r 3).miss (e 3) empty = 1 := by
  apply (OracleComp.prEvent_eq_one_iff _ _).2
  intro z hz
  unfold Replay.trials at hz
  obtain ⟨x,hx,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  cases (OracleComp.eq_of_mem_support_pure (ctx 3) (y := x) hx)
  obtain ⟨w,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have noneAt (i : Fin (r 3).M) : (r 3).find empty (ctx 3) w i = pure (none,0) := by
    unfold Replay.find
    dsimp only
    split
    · rfl
    split
    · rfl
    split <;> rfl
  rw [funext noneAt] at hz
  obtain ⟨t,ht,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  cases (OracleComp.eq_of_mem_support_pure _ (y := z) hz)
  have he : t = fun _ => (none,0) := by
    have hu : ∀ l : Nat, independent l (X := fun _ => (r 3).Attempt)
        (fun _ => pure (none,0)) = pure (fun _ => (none,0)) := by
      intro l; induction l with
      | zero => rw [independent]; congr 1; funext i; exact Fin.elim0 i
      | succ k ih =>
        rw [independent,ih]
        simp only [pure_bind]
        congr 1
        funext i
        cases i using Fin.cases <;> rfl
    rw [hu] at ht
    exact OracleComp.eq_of_mem_support_pure _ ht
  cases he
  refine ⟨⟨trivial,?_⟩,?_⟩
  · intro i
    change Fin 3 at i
    fin_cases i <;> exact ⟨trivial,_,rfl,trivial⟩
  · rintro ⟨_,bad,_⟩
    change (none : Option Unit) = some _ at bad
    contradiction

-- A four-word oracle, three independent verifier addresses and no prior
-- occupancy. Empty search always misses. The claimed upper bound is 3/4.
-- NEG Prop.afterShows
example : drop% 10 (fun h : Prop.afterShows =>
    h (r 3) Profile.ps b 3 1 empty (e 3) (x 3 empty)) := by
  refine ⟨by decide,uniformKey 3 _,policy 3 _,supply 3 _,shows 3 _,rfl,rfl,
    fun _ => layout 3,faithful 3,?_,resolves 3 _,survives 3 _,reporter 3 _,?_⟩
  · intro hh
    have hz := ((hh 0).1 []).mp (by simp [empty,possible])
    exact (List.not_mem_nil (a := (1 : Fin 4))) ((hz.2 1).mpr (by decide))
  · intro h
    have low := h.2.2.1
    have hr : (x 3 empty).residual (e 3) empty = 0 := by
      unfold Installation.residual
      rw [never _ _ (fun z hz => by obtain ⟨_,_,hh⟩ := hz; exact hh),
          never _ (e 3).localEvent (fun _ hh => hh),add_zero]
    have he : (x 3 empty).exposure Profile.ps b 3 = 0 := by
      unfold Installation.exposure Service.charge mean
      have zero (k : (x 3 empty).Key) : (x 3 empty).price 3 k = fun _ _ _ => 0 :=
        by funext a d t; change (↑(0:Nat) : Cost) / 3 = 0; simp
      simp [zero]
    rw [emptyMiss,hr,he] at low
    change (1 : Cost) ≤ (0 : Cost) / (Fintype.card Unit : Cost) +
      (↑(3 : Nat) : Cost) * (1 / (Fintype.card (Fin 4) : Cost)) + 0 + 0 + 0 at low
    norm_num at low
    change (1 : Cost) ≤ 3 / 4 at low
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))] at low
    norm_num at low

end Multi
end Sanity
