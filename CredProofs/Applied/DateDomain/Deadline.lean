import CredProofs.Applied.DateDomain.Setup

/-! The additional proof uses the unmodified single-member game.
Its verification input includes a writer-selected commitment parameter.
Charge a compatible-pair miss and the native exceptional output separately. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Plan
variable (s : Plan r G)


def partner (z : s.d.star.Output) (y : s.limit.Proof) : Prop :=
  ∃ p, z.2.2 = some p ∧ s.limit.compatible z.1 (z.2.1.chosen (0:Fin 1)) p y

def localPair : Challenge :=
  { s.d.star with Witness := s.limit.Proof, valid _ := s.partner }

def decode (z : s.d.star.Output) (y : s.limit.Proof) : Option s.d.star.Witness := do
  let p ← z.2.2
  match s.limit.read p y with
  | .inr _ => none
  | .inl (v,u) => some ⟨fun _ => (v : ZMod r),fun _ => u,()⟩

def alternative (z : s.d.star.Output) (y : s.limit.Proof) : Prop :=
  ∃ p e, z.2.2 = some p ∧ s.limit.compatible z.1 (z.2.1.chosen (0:Fin 1)) p y ∧
    s.limit.read p y = .inr e

theorem deadlineRead (h : s.d.star.Public) (z : s.d.star.Output) (y : s.limit.Proof)
    (matchAt : s.partner z y) :
    succeeds (s.d.star.valid h z) (s.decode z y) ∨ s.alternative z y := by
  obtain ⟨p,hp,pair⟩ := matchAt
  have res := s.limit.extracted _ _ _ _ pair
  cases eq : s.limit.read p y with
  | inr e => exact .inr ⟨p,e,hp,pair,eq⟩
  | inl v =>
    obtain ⟨n,b⟩ := v
    rw [eq] at res
    left
    refine ⟨⟨fun _ => (n : ZMod r),fun _ => b,()⟩,?_,?_,?_⟩
    · unfold decode
      rw [hp]
      simp only [Option.bind_eq_bind,Option.bind_some,eq]
    · change (n : ZMod r).val ≤ s.limit.hi
      rw [ZMod.val_cast_of_lt (lt_of_le_of_lt res.2.1 s.limit.fits)]
      exact res.2.1
    · intro i
      have hh : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      subst i
      exact res.2.2.symm

variable {T : Type} (t : Law T) (p : s.d.star.Writer T) (m : s.localPair.Reader T)

def extra : s.d.star.Reader T := fun h v =>
  return (← m h v).bind (s.decode (p h v))

def exception : Cost :=
  probability (s.localPair.run t p m) fun z =>
    s.d.star.accepts z.1 z.2.1 ∧ succeeds (s.alternative z.2.1) z.2.2

theorem deadlineBound :
    s.d.star.miss t p (s.extra p m) ≤ s.localPair.miss t p m + s.exception t p m := by
  have law : s.d.star.run t p (s.extra p m) =
      (fun z => (z.1,z.2.1,z.2.2.bind (s.decode z.2.1))) <$> s.localPair.run t p m := by
    simp only [Challenge.run,extra,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
    rfl
  unfold Challenge.miss exception probability
  erw [law,prEvent_map]
  refine le_trans ?_ (prEvent_or_le _ _ _)
  refine prEvent_mono _ _ _ fun z miss => ?_
  by_cases ok : succeeds (s.partner z.2.1) z.2.2
  · obtain ⟨y,h,matchAt⟩ := ok
    rcases s.deadlineRead z.1 _ _ matchAt with good|bad
    · apply False.elim
      apply miss.2
      dsimp only
      rw [h]
      exact good
    · exact .inr ⟨miss.1,y,h,bad⟩
  · exact .inl ⟨miss.1,ok⟩

/-- The same partner routine must achieve both bounds on the actual class.
No claim for unrestricted choices of generators or programming of the seed. -/
def deadlineInputs (z : s.d.star.Rules) (D E : Cost) : Prop :=
  ∀ (T : Type) (t : Law T) (p : s.d.star.Writer T), z.writer T t p →
    ∃ m : s.localPair.Reader T, z.reader T t p (s.extra p m) ∧
      s.localPair.miss t p m ≤ D ∧ s.exception t p m ≤ E

theorem deadline {z : s.d.star.Rules} {D E : Cost} (ok : s.deadlineInputs z D E) :
    s.d.star.Knowledge z (D+E) := by
  intro T t p a
  obtain ⟨m,admitted,first,second⟩ := ok T t p a
  exact ⟨_,admitted,(s.deadlineBound t p m).trans (add_le_add first second)⟩

end Plan
end
end CredProofs.DateDomain
