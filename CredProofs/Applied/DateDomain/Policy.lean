import CredProofs.Applied.DateDomain.Knowledge
import CredProofs.Theory.Composition.Issuance

/-! A policy only governs the issuer. Propagate its guarantee along the
actual stateful signing interaction, including refusals and early returns. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Provider
variable {s : Plan r G} (x : Provider s)
open Theory.Composition.Issuance
variable (g : Early x.old)


def Policy : Prop :=
  ∀ i m, g.permitted i m = true → (m 0 : ZMod r).val + s.span.hi < r

def logOK (l : List (Early.Vector s.c 2)) : Prop :=
  ∀ m ∈ l, (m 0 : ZMod r).val + s.span.hi < r

theorem stepOK (policy : x.Policy g) (i : Unit) (d : g.Secret) (clean : logOK (s:=s) d.2)
    (m : Early.Vector s.c 2) (z : Option x.auth.Credential × g.Secret)
    (hz : possible (g.step i d m) z) : logOK (s:=s) z.2.2 := by
  by_cases allowed : g.permitted i m = true
  · simp only [possible,Early.step,allowed,↓reduceIte,mem_support_bind_iff,mem_support_pure_iff] at hz
    obtain ⟨⟨a,t⟩,_,rfl⟩ := hz
    intro w h
    cases a with
    | none => exact clean w h
    | some a =>
      change w ∈ d.2 ++ [m] at h
      rw [List.mem_append,List.mem_singleton] at h
      rcases h with mem|rfl
      · exact clean w mem
      · exact policy i _ allowed
  · simp only [possible,Early.step,allowed,Bool.false_eq_true,↓reduceIte,mem_support_pure_iff] at hz
    subst z
    exact clean

theorem throughSigning (policy : x.Policy g) (i : Unit) {T : Type} (n : ℕ)
    (d : g.Secret) (clean : logOK (s:=s) d.2)
    (p : Law (Client (Early.Vector s.c 2) (Option x.auth.Credential) T n))
    (z : T × g.Secret) (hz : possible (interact (g.step i) n d p) z) :
    logOK (s:=s) z.2.2 := by
  induction n generalizing d with
  | zero =>
    erw [possible,interact,support_map] at hz
    obtain ⟨_,_,rfl⟩ := hz
    exact clean
  | succ n ih =>
    rw [possible,interact,mem_support_bind_iff] at hz
    obtain ⟨a,_,mem⟩ := hz
    rcases a with t|⟨m,next⟩
    · rw [mem_support_pure_iff] at mem
      subst z
      exact clean
    · rw [mem_support_bind_iff] at mem
      obtain ⟨y,hy,rest⟩ := mem
      exact ih y.2 (x.stepOK g policy i d clean m y hy) (next y.1) rest

variable {T : Type} {cap : ℕ} (w : g.Wallet T cap) (e : g.Extract T)

theorem loggedDomain (policy : x.Policy g) (z) (hz : possible (g.run w e) z) :
    logOK (s:=s) z.2.2.1 := by
  simp only [possible,Early.run,Early.earlyRun,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨_,_,_,⟨⟨i,st⟩,_,⟨v,d⟩,hd,_,_,rfl⟩,_,_,rfl⟩ := hz
  exact x.throughSigning g policy i cap (st,[]) (fun _ h => by cases h) _ (v,d) hd

theorem trialLaw :
    x.earlier.run (g.marginal w) (g.writer w) e =
      (fun z => (z.1,g.writer w z.1 z.2.1,z.2.2.2)) <$> g.run w e := by
  exact public_law g w e

/-- Either the returned pair is an unlogged authentication in the real
signature game, or its own log membership supplies the missing domain. -/
theorem loggedBound (key : g.key = x.key) (policy : x.Policy g) :
    g.miss w e ≤ x.guardMiss (g.marginal w) (g.writer w) e + g.forge (g.forward w e) := by
  have law := forward_preserves_log_and_output_law g _ _ w e
  dsimp only [sameLaw] at law
  unfold Early.miss guardMiss Early.forge probability
  erw [x.trialLaw g w e,prEvent_map,← law.prEvent_eq,prEvent_map]
  refine le_trans ?_ (prEvent_or_le _ _ _)
  apply prEvent_mono_of_support
  intro z hz miss
  by_cases ok : succeeds (x.guarded z.1 (g.writer w z.1 z.2.1)) z.2.2.2
  · obtain ⟨a,found,cr,h⟩ := ok
    right
    refine ⟨(a.1.messages,a.1.credential),
      congrArg (Option.map fun y => (y.1.messages,y.1.credential)) found,?_,?_⟩
    · rw [key]
      exact cr.1
    · intro mem
      have valid := h (x.loggedDomain g w e policy z hz _ mem)
      apply miss.2
      refine ⟨a,found,?_,mem⟩
      rw [key]
      exact valid
  · left
    refine ⟨?_,ok⟩
    have h := miss.1.2
    rw [key] at h
    exact h

end Provider
end
end CredProofs.DateDomain
