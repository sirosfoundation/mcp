import CredProofs.Security.Issuer.BbsRegistration
import CredProofs.Security.Issuer.KeyedRegistration
import Audit.Sanity.RowCoins
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives CredProofs.Schemes
open OracleComp
noncomputable section
namespace Sanity.Rows
set_option maxHeartbeats 2600000

namespace Public
def x := client reg 1 0 three (fun _ => 0) Profile.bbs

theorem reporter : x.reporter Profile.bbs budget PairTest.other := by
  unfold Installation.reporter
  conv_lhs => whnf
  conv_rhs => whnf
  congr 1
  funext j
  fin_cases j
  all_goals
    conv_lhs => whnf
    conv_rhs => whnf
    congr 1
    funext k
    fin_cases k <;> rfl

theorem policy : x.policy Profile.bbs budget := by
  refine ⟨⟨rfl,Function.bijective_id,Draw.equalAtoms,one_ne_zero,one_ne_zero⟩,
    ?_,fun _ _ h => Bool.noConfusion h,(fun h => by cases h),?_⟩
  · intro test; rfl
  · exact fun k _ _ _ a ha => ⟨k,rfl,a,ha⟩

theorem supply : x.supply Profile.bbs 3 := by
  intro _ k hk
  change Draw.Kˣ at k
  cases (OracleComp.eq_of_mem_support_pure (1 : Draw.Kˣ) (y := k) hk)
  exact provision

theorem installed : reg.Decomposes :=
  Security.Issuer.BbsRegistration.realized id Draw.fieldDraw 1
    (fun a b : Draw.K => a*b) 1 0 Y (fun _ => 0) id Draw.m (fun w => w 3)
    (fun _ : Unit => .inl (0,0,0))

-- POS Schemes.Provider.bbsDecomposes
example : reg.Decomposes := installed

-- ROW BBS
example : premises% (fun h : Prop.afterShows =>
    h (game reg 1 0 three) Profile.bbs budget 3 1 PairTest.other (reader reg 1 0 three) x) :=
  ⟨installed,by decide,rfl,policy,supply,shows reg 1 0 three (fun _ => 0) Profile.bbs 3 split,
    rfl,rfl,fun _ => layout reg 1 0 three (Profile.bbs.cells budget) 3 (by decide),threeOK reg 1 0,PairTest.order,
    resolves reg 1 0 three,survives reg 1 0 three (fun _ => 0) Profile.bbs,reporter,trivial⟩
example : possible (reg.sign 1 0) (some sig) ∧ possible (reg.sign 1 0) none := by
  rw [signed]
  simp only [possible,support_map]
  exact ⟨⟨1,by simp,rfl⟩,⟨0,by simp,rfl⟩⟩
end Public

namespace Registered
def x (p : Profile) := client reg 1 () four id p
theorem fits (p : Profile) (h : p = .keyed ∨ p = .multiple) : reg.fits p :=
  ⟨h,Function.bijective_id,atoms,by decide,by decide,by decide,by decide,
    fun _ _ _ => Subsingleton.elim _ _⟩

theorem verify (p : Profile) : p = Profile.multiple →
    ∃ cast : Fin (game reg 1 () four).M ≃ Fin 4,
      ∀ k (z : Unit × Bool) (w : Fin 4 → Word),
        (∀ i, (x p).port.address z (cast i) = (game reg 1 () four).address z.2 i) ∧
        ((x p).judge k z w = true ↔ (game reg 1 () four).structureOK ((x p).publish k) z.1 z.2 ∧
          ∀ i, (game reg 1 () four).binds z.1 z.2 i ∧
            (game reg 1 () four).verify ((x p).publish k) z.2 i (w (cast i))) :=
  fun _ => ⟨Equiv.refl _,fun _ _ _ => ⟨fun _ => rfl,
    fun h => ⟨h,fun _ => ⟨trivial,trivial⟩⟩,fun h => h.1⟩⟩

theorem policy (p : Profile) (h : p = .keyed ∨ p = .multiple) : (x p).policy p budget := by
  refine ⟨fits p h,?_,fun _ _ bad => Bool.noConfusion bad,verify p,?_⟩
  · have eq : Prod.fst <$> (x p).prior p budget = (game reg 1 () four).first := by
      rcases h with rfl|rfl
      all_goals
        conv_lhs => whnf
        conv_rhs => whnf
        congr 1
        funext i
        fin_cases i <;> rfl
    rw [eq]
    exact law _
  · exact fun k _ _ _ a ha => ⟨k,rfl,a,ha⟩

theorem installed : reg.Decomposes :=
  Security.Issuer.KeyedRegistration.realized id field U H 0 (fun _ => 0) U H id
    (fun _ : Unit => (H,zeroVec)) (fun _ : Unit => ⟨none,[],none⟩)

-- POS Schemes.Provider.sharpDecomposes
example : reg.Decomposes := installed

-- ROW keyed
example : premises% (fun h : Prop.afterShows =>
    h (game reg 1 () four) Profile.keyed budget 2 1 PairTest.other
      (reader reg 1 () four) (x Profile.keyed)) :=
  ⟨installed,by decide,rfl,policy _ (Or.inl rfl),(fun h => by cases h),
    shows reg 1 () four id Profile.keyed 2 split,rfl,rfl,
    fun _ => layout reg 1 () four _ 1 (by decide),fourOK reg 1 (),PairTest.order,
    resolves reg 1 () four,survives reg 1 () four id Profile.keyed,(by unfold Installation.reporter; rfl),trivial⟩

-- ROW multiple
example : premises% (fun h : Prop.afterShows =>
    h (game reg 1 () four) Profile.multiple budget 2 1 PairTest.other
      (reader reg 1 () four) (x Profile.multiple)) :=
  ⟨installed,by decide,rfl,policy _ (Or.inr rfl),(fun h => by cases h),
    shows reg 1 () four id Profile.multiple 2 split,rfl,rfl,
    fun _ => layout reg 1 () four _ 1 (by decide),fourOK reg 1 (),PairTest.order,
    resolves reg 1 () four,survives reg 1 () four id Profile.multiple,(by unfold Installation.reporter; rfl),trivial⟩
example : possible (reg.sign 1 ()) (some sig) ∧ possible (reg.sign 1 ()) none := by
  rw [signed]
  simp only [possible,support_map]
  exact ⟨⟨0,by simp,rfl⟩,⟨1,by simp,rfl⟩⟩
end Registered
end Sanity.Rows
