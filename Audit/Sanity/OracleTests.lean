import Audit.Sanity.Support
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

def table : Table Unit Unit := fun _ => some ()
def oracleU : Oracle Unit Unit := ⟨inferInstance,pure ()⟩
def held : History oracleU where
  Public := Bool
  Credential := Unit
  Agent := Bool
  Request := Bool
  Packet := Bool
  init _ := pure (false,table)
  rounds _ := 2
  budget _ _ := 0
  choose _ _ a _ := pure (a,a)
  update _ _ a _ _ := pure (!a)
  showReal _ _ q t := pure ⟨some q,t,some true,t⟩
def publish : held.Simulator := fun g => held.showReal g ()
def cost : held.Public → held.Request → Table Unit Unit → Cost := fun _ _ _ => 0
theorem free : held.charge cost (pure (true,())) = 0 := by
  unfold History.charge mean
  simp [cost]
-- POS Th.history
example : instance% (fun h : Th.history => h.2 held (pure true) publish cost (pure (true,()))) :=
  ⟨law _,fun _ _ _ _ _ _ => le_of_eq (dd _),le_of_eq ((dd _).trans free.symm)⟩

-- NEG Th.history
example : drop% 1 (fun h : Th.history => h.2 held (pure false) publish cost (pure (true,()))) := by
  have diff : distance (held.real (pure (true,()))) (held.simulated publish (pure false)) = 1 := by
    apply apart
    intro eq
    exact (show true ≠ false by decide) (congrArg Prod.fst eq)
  refine ⟨?_,fun _ _ _ _ _ _ => le_of_eq (dd _),by rw [diff,free]; simp⟩
  intro eq
  have e : probability (pure true) (· = true) = probability (pure false) (· = true) :=
    eq (· = true)
  simp at e

def d (yes : Bool) : Ordered oracleU where
  Public := Unit
  Secret := Unit
  Packet := Unit
  rounds := 1
  initial := table
  prepare t := pure (some ((),()),t)
  call _ _ _ t := pure (some ((),()),t)
  release _ := pure (some ())
  verify _ t := pure (yes,t)
  good _ _ _ := True
def showOrd : (d true).Simulator :=
  ⟨fun t => pure (some (),t),fun _ _ t => pure (some (),t)⟩
theorem onPure {A : Type} (a : A) (b : A) : possible (pure a) b ↔ b = a :=
  ⟨fun h => OracleComp.eq_of_mem_support_pure a h,by rintro rfl; simp [possible]⟩
theorem oldOK {t : Table Unit Unit} : Oracle.extendsTable t t :=
  ⟨Set.toFinite _,fun _ _ h => h⟩

-- POS Th.ordered
example :
    instance% (fun h : Th.ordered => (h (d true)).1 0 (fun _ => 0)) ∧
    instance% (fun h : Th.ordered => (h (d true)).2 showOrd 0 (fun _ => 0)) := by
  classical
  constructor
  · simp [Ordered.reliable,Ordered.intact,Ordered.path,Ordered.transition,Ordered.finish,
      Ordered.view, Ordered.real,d,evolve,CredProofs.succeeds,onPure]
  · refine ⟨⟨Set.toFinite _,?_,?_,?_,?_,?_⟩,⟨le_of_eq (dd _),?_⟩,?_⟩
    · intro a ha; have eq := (onPure (some ((),()),table) _).mp ha; subst a; exact oldOK
    · intro a ha; have eq := (onPure (some (),table) _).mp ha; subst a; exact oldOK
    · rintro i _ ⟨a,t⟩ y _ hy
      cases a
      · have eq := (onPure (none,t) y).mp hy; subst y; exact oldOK
      · have eq := (onPure (some ((),()),t) y).mp hy; subst y; exact oldOK
    · rintro i _ ⟨a,t⟩ y _ hy
      cases a <;> simp [Ordered.publicStep,showOrd,onPure] at hy <;> subst y <;> exact oldOK
    · intro p t v _ hv; have eq := (onPure (true,t) v).mp hv; subst v; exact oldOK
    · rintro i _ ⟨a,t⟩ _
      cases a <;> exact le_of_eq (dd _)
    · exact (le_of_eq (dd _)).trans zero_le

-- NEG Th.ordered
example : drop% 1 (fun h : Th.ordered => (h (d false)).1 0 (fun _ => 0)) := by
  classical
  simp [Ordered.reliable,Ordered.intact,Ordered.path,Ordered.transition,Ordered.finish,
    Ordered.view, Ordered.real,d,evolve,CredProofs.succeeds,onPure]

-- POS Lem.historyAt
example : instance% (fun h : Lem.historyAt => h held publish cost true ()) := by
  refine ⟨fun _ _ _ => (dd _).le,?_⟩
  change distance (held.prefixLaw publish true _) (held.prefixLaw publish true _) ≤ _
  rw [dd]
  exact bot_le

-- The headline also supplies the fixed-pair conclusion.
example : instance% (fun h : Th.history => h.1 held publish cost true ()) := by
  refine ⟨fun _ _ _ => (dd _).le,?_⟩
  change distance (held.prefixLaw publish true _) (held.prefixLaw publish true _) ≤ _
  rw [dd]
  exact bot_le

end Sanity
