import CredProofs.Security.Issuer.PsRegistration
import Audit.Sanity.PairTest
import Mathlib.Algebra.Field.ZMod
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
abbrev Binary := ZMod 2
def svc : Service (o n) :=
  ⟨1,Unit,Unit,Unit,Binary × Binary,Unit,Unit,fun _ => pure ((),()),fun _ => true,
   fun _ => pure none,fun _ _ _ _ t => pure ((),t)⟩
def reg : Provider Unit Unit Unit Unit (Binary × Binary) Unit :=
  .ps (fun _ => ((1:Binaryˣ),fun _ => 1)) (pure 1) (1:Binary) (1:Binary) (fun u v : Binary => u*v)
    (fun _ => ()) (fun _ _ => 0) (fun _ => ((),0,0))
def before : Installation (r n) where
  Key := Unit
  Aux := Unit
  Bare := Unit
  Out := Unit
  keys := pure ()
  registration := reg
  base := svc n
  admission _ _ := true
  showAt _ _ _ _ _ t := pure ((),t)
  row := id
  depth := 1
  plan _ := pure (.inr (.direct (),fun _ => pure ()))
  port := ⟨1,Unit,pure (),id,fun _ _ => (),fun _ _ => 0⟩
  controller _ := pure (.inl ())
  judge _ _ _ := false
  halted := ()
  nonce := id
  strip := id
  released := some
  request := id
  notice _ _ _ _ t := pure ((),t)
  count _ _ _ _ := 0
  report _ _ _ _ := none
  provider := pure ⟨(),1,0,[()],none⟩

def x (sh : (Fin (n+1)) → Law (List (Fin (n+1)))) : Installation (r n) :=
  {before n with provider := (before n).switched Profile.ps b sh}

variable (sh : (Fin (n+1)) → Law (List (Fin (n+1))))
theorem unitCoin : uniform (pure (1 : Binaryˣ)) := by
  intro a
  have eq : a = 1 := (by decide : ∀ a : Binaryˣ, a = 1) a
  rw [eq]
  simp

theorem policy : (x n sh).policy Profile.ps b :=
  by
    refine ⟨⟨rfl,⟨?_,?_⟩,unitCoin,one_ne_zero,one_ne_zero⟩,law _,?_,?_,fun _ _ _ _ _ _ => trivial⟩
    · exact fun a b _ => Subsingleton.elim (α := Unit) a b
    · rintro ⟨u,v⟩
      have one : ∀ a : Binaryˣ, a = 1 := by decide
      exact ⟨(),Prod.ext (one u).symm (funext fun i => (one (v i)).symm)⟩
    · exact fun _ _ h => Bool.noConfusion h
    · intro h; cases h

theorem supply : (x n sh).supply Profile.ps 2 :=
  fun h => by cases h

theorem shows : (x n sh).shows Profile.ps b 2 := by
  intro k _
  refine ⟨?_,fun _ _ _ _ _ _ => Nat.zero_le _,?_⟩
  · intro _ _ _ _ _ _ _ t _ out ho
    cases (OracleComp.eq_of_mem_support_pure ((),t) (y := out) ho)
    exact ⟨⟨Set.toFinite _,fun _ _ h => h⟩,[],Nat.zero_le _,fun i h hh => by
      change (t i).isSome = true at hh
      rw [h] at hh
      contradiction⟩
  · intro _ a _
    refine ⟨fun _ _ => ⟨PS.issue (pure (1 : Binaryˣ)) (1:Binary)
      (1,fun _ => 1) (fun _ => 0),law _,le_of_eq (dd _)⟩,?_⟩
    intro _ _ _ _ _ _ _ _ _
    exact (le_of_eq (dd _)).trans zero_le

theorem survives : (x n sh).survives Profile.ps b (e n) sh :=
  ⟨(fun h => by cases h),fun _ _ _ _ _ _ h => False.elim h⟩

theorem reporter : (x n sh).reporter Profile.ps b sh :=
  rfl

-- POS Recovery.entries
example : premises% (fun h : Recovery.entries =>
    h (r 1) false true 0 0 1 PairTest.other (e 1)) :=
  ⟨rfl,rfl,layout 1,faithful 1,PairTest.order,resolves 1 _,trivial⟩

theorem installed : reg.Decomposes :=
  Security.Issuer.PsRegistration.realized (fun _ : Unit => ((1:Binaryˣ),fun _ => 1))
    (pure 1) (1:Binary) (1:Binary) (fun u v : Binary => u*v)
    (fun _ => ()) (fun _ : Unit => fun _ => 0) (fun _ : Unit => ((),0,0))

-- POS Schemes.Provider.psDecomposes
example : reg.Decomposes := installed

-- POS Prop.afterShows
example : premises% (fun h : Prop.afterShows =>
    h (r 1) Profile.ps b 2 1 PairTest.other (e 1) (x 1 PairTest.other)) :=
  ⟨installed,by decide,rfl,policy 1 _,supply 1 _,shows 1 _,rfl,rfl,
    fun _ => layout 1,faithful 1,PairTest.order,resolves 1 _,survives 1 _,reporter 1 _,trivial⟩
def empty (_ : Fin 4) : Law (List (Fin 4)) := pure []

def noAlternatives {l : Nat} (_ : Fin (l+1)) : Law (List (Fin (l+1))) := pure []

theorem emptyMissFor (l : Nat) : (r l).miss (e l) noAlternatives = 1 := by
  apply (OracleComp.prEvent_eq_one_iff _ _).2
  intro z hz
  unfold Replay.trials at hz
  obtain ⟨x,hx,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  cases (OracleComp.eq_of_mem_support_pure (ctx l) (y := x) hx)
  obtain ⟨w,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have noneAt (i : Fin (r l).M) : (r l).find noAlternatives (ctx l) w i = pure (none,0) := by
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
    have hu : ∀ n : Nat, independent n (X := fun _ => (r l).Attempt)
        (fun _ => pure (none,0)) = pure (fun _ => (none,0)) := by
      intro n; induction n with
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

theorem emptyMiss : (r 3).miss (e 3) empty = 1 := emptyMissFor 3

/- C17. A singleton reply space has exactly one accepting reply. The
   only admissible search order is empty. Excluding the given reply
   admits width zero, while the actual reader always misses. -/
theorem singletonOrder : Replay.randomOrder (noAlternatives (l := 0)) := by
  intro w
  refine ⟨fun xs => ?_,?_⟩
  · have eq : ∀ v : Fin 1, v = w := fun _ => Subsingleton.elim _ _
    cases xs with
    | nil => simp [possible,noAlternatives,eq]
    | cons x xs =>
      constructor
      · intro h
        cases OracleComp.eq_of_mem_support_pure [] (y := x :: xs) h
      · exact fun h => False.elim (((h.2 x).mp (List.mem_cons_self)) (eq x))
  · intro xs ys hx hy
    cases OracleComp.eq_of_mem_support_pure [] (y := xs) hx
    cases OracleComp.eq_of_mem_support_pure [] (y := ys) hy
    rfl

example : ∀ i w, Replay.cover 0 (fun v => v ≠ w ∧ ¬ (r 0).compatible i w v) :=
  fun _ _ => ⟨[],le_rfl,fun _ h => False.elim (h.1 (Subsingleton.elim (α := Fin 1) _ _))⟩

-- C17 NEG Th.replay, separate from the random-order probe.
example : drop% 1 (fun h : Th.replay =>
    h (r 0) {budget with width := 0} noAlternatives (e 0)) := by
  refine ⟨?_,faithful 0,singletonOrder,resolves 0 _,?_⟩
  · rintro ⟨_,_,_,_,_,_,cover,noSelf,_⟩
    obtain ⟨xs,hx,mem⟩ := cover (0 : Fin 3) 0
    have zero : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hx)
    subst xs
    exact List.not_mem_nil (mem 0 (noSelf (0 : Fin 3) 0))
  · intro h
    have lo := h.2.2.1
    rw [emptyMissFor 0,never _ (e 0).issuerEvent (fun _ x => x),
      never _ (e 0).localEvent (fun _ x => x)] at lo
    change (1 : Cost) ≤ (0 : Cost) / (Fintype.card Unit : Cost) + (3 : Cost) *
      (0 / (Fintype.card (Fin 1) : Cost)) + 0 + 0 at lo
    norm_num at lo

-- A four-word oracle, three independent verifier addresses and no prior
-- occupancy. Empty search always misses. The claimed upper bound is 3/4.
-- NEG Prop.afterShows
example : drop% 11 (fun h : Prop.afterShows =>
    h (r 3) Profile.ps b 2 1 empty (e 3) (x 3 empty)) := by
  refine ⟨installed,by decide,rfl,policy 3 _,supply 3 _,shows 3 _,rfl,rfl,
    fun _ => layout 3,faithful 3,?_,resolves 3 _,survives 3 _,reporter 3 _,?_⟩
  · intro hh
    have hz := ((hh 0).1 []).mp (by simp [empty,possible])
    exact (List.not_mem_nil (a := (1 : Fin 4))) ((hz.2 1).mpr (by decide))
  · intro h
    have low := h.2.2.1
    have hr : (x 3 empty).residual (e 3) empty = 0 := by
      unfold Installation.residual
      rw [never _ _ (fun z hz => by
        obtain ⟨_,_,i,hi⟩ := hz
        change Fin 5 at i
        fin_cases i
        · exact hi.1.1 rfl
        all_goals exact hi),
          never _ (e 3).localEvent (fun _ hh => hh),add_zero]
    have he : (x 3 empty).exposure Profile.ps b 2 = 0 := by
      unfold Installation.exposure mean
      have zero (k : (x 3 empty).Key) : (x 3 empty).price 2 k = fun _ _ _ => 0 :=
        by funext a d t; change (↑(0:Nat) : Cost) / 2 = 0; simp
      simp [zero]
    rw [emptyMiss,hr,he] at low
    change (1 : Cost) ≤ (0 : Cost) / (Fintype.card Unit : Cost) +
      (↑(3 : Nat) : Cost) * (1 / (Fintype.card (Fin 4) : Cost)) + 0 + 0 + 0 at low
    norm_num at low
    change (1 : Cost) ≤ 3 / 4 at low
    rw [ENNReal.le_div_iff_mul_le (.inl (by norm_num)) (.inl (by norm_num))] at low
    norm_num at low

-- A keyed DATE shape with three additional word collection queries.
def rc : Replay (Fin 3) (Fin 2) (o 1) :=
  {r 1 with q := 3,ask := fun _ _ _ _ a _ => some a}

instance : Fintype rc.Nonce := inferInstanceAs (Fintype Unit)
def ec : rc.Reader where
  Part _ := Unit
  localRead _ _ _ _ _ := some ()
  assemble _ _ _ _ := some ()
  issuerEvent _ := False
  localEvent _ := False

-- POS Recovery.capped
example : premises% (fun h : Recovery.capped => h rc 0 0 1 4 PairTest.other ec) := by
  refine ⟨rfl,rfl,?_,?_,PairTest.order,?_,trivial⟩
  · have l := layout 1
    exact ⟨l.1,l.2.1,l.2.2.1,l.2.2.2.1,
      fun _ => ⟨[()],le_rfl,fun _ _ => List.mem_singleton_self _⟩,l.2.2.2.2.2⟩
  · intro x hx words
    cases (OracleComp.eq_of_mem_support_pure (ctx 1) (y := x) hx)
    refine ⟨⟨Set.toFinite _,fun _ _ h => by contradiction⟩,?_,?_,?_⟩
    · intro i; change Fin 3 at i; fin_cases i <;> rfl
    · intro a j _ hh
      change Fin 6 at j
      have hu := hh.1
      have firstAt := hh.2
      fin_cases j <;> simp only [rc, r, Replay.run, Replay.prover, Replay.answer] at hu
      all_goals try (cases hu; rfl)
      · exact False.elim (firstAt (0:Fin 6) (by decide) hh.1)
      · exact False.elim (firstAt (1:Fin 6) (by decide) hh.1)
      · exact False.elim (firstAt (2:Fin 6) (by decide) hh.1)
    · intro j v _
      change Fin 6 at j; fin_cases j <;> rfl
  · intro z hz _ _
    unfold possible Replay.trials at hz
    obtain ⟨a,ha,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases (OracleComp.eq_of_mem_support_pure (ctx 1) (y := a) ha)
    obtain ⟨w,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    obtain ⟨y,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
    cases (OracleComp.eq_of_mem_support_pure _ (y := z) hz)
    exact .inl ⟨(),rfl,⟨(),List.mem_singleton_self _,trivial⟩⟩

end Multi
end Sanity
