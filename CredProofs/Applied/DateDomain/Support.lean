import CredProofs.Applied.DateDomain.Policy

/-! A weaker question on the same wallet. Transfer a one-coordinate
bound from an explaining record to the reader. This only gives an opening
on nonce-valid submissions. It does not show that the return is logged. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

omit [AddCommGroup G] [Module (ZMod r) G] in
theorem oneCoordinate {L : ℕ} (a b : Fin L) (D : ℕ) (rows : List (Fin L → ZMod r))
    (v : Fin L → ZMod r) (support : ∃ w ∈ rows, v a = w a)
    (policy : ∀ w ∈ rows, (w a).val + D < r) (short : (v b - v a).val ≤ D) :
    (v a).val ≤ (v b).val := by
  obtain ⟨w,mem,eq⟩ := support
  exact sound (eq.symm ▸ policy w mem) short

namespace Provider
variable {s : Plan r G} (x : Provider s)
open Theory.Composition.Issuance
variable (g : Early x.old) {T : Type} {cap : ℕ} (w : g.Wallet T cap) (e : g.Extract T)

def walletOpen : Cost :=
  probability (g.run w e) fun z =>
    g.accepted w z.1 z.2.1 ∧ ¬ succeeds
      (x.earlier.valid z.1 (g.writer w z.1 z.2.1)) z.2.2.2

/-- Only the earlier value has to match. The source witness may depend on
the return. It is not supplied to the reader. -/
def matchesFirst (h : x.old.Parameters) (v : g.Tape T) (l : List (Early.Vector s.c 2))
    (a : x.Return) : Prop :=
  ∃ b, g.recovered w h v l b ∧ a.1.messages 0 = b.1.messages 0

def mismatch : Cost :=
  probability (g.run w e) fun z =>
    g.accepted w z.1 z.2.1 ∧ (∃ b, g.recovered w z.1 z.2.1 z.2.2.1 b) ∧
    succeeds (fun a => x.guarded z.1 (g.writer w z.1 z.2.1) a ∧
      ¬ x.matchesFirst g w z.1 z.2.1 z.2.2.1 a) z.2.2.2

theorem supportBound (key : g.key = x.key) (policy : x.Policy g) (pub : g.publicVectors) :
    x.walletOpen g w e ≤ g.unsupported w +
      x.guardMiss (g.marginal w) (g.writer w) e + x.mismatch g w e := by
  unfold walletOpen Early.unsupported guardMiss mismatch probability
  erw [← (retained_law g w e).prEvent_eq,prEvent_map,x.trialLaw g w e,prEvent_map]
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add (prEvent_or_le _ _ _) le_rfl))
  apply prEvent_mono_of_support
  intro z hz miss
  by_cases row : ∃ b, g.recovered w z.1 z.2.1 z.2.2.1 b
  · by_cases ok : succeeds (x.guarded z.1 (g.writer w z.1 z.2.1)) z.2.2.2
    · obtain ⟨a,found,cr,h⟩ := ok
      refine .inr ⟨miss.1,row,a,found,⟨cr,h⟩,?_⟩
      rintro ⟨b,good,eq⟩
      have lo := x.loggedDomain g w e policy z hz _ good.2
      apply miss.2
      refine ⟨a,found,h ?_⟩
      rw [eq]
      exact lo
    · refine .inl (.inr ⟨?_,ok⟩)
      have h := miss.1.2
      rw [key] at h
      exact h
  · exact .inl (.inl ⟨miss.1,mt
      (explains_iff_exists_recovered g _ _ w z.1 z.2.1 z.2.2.1 pub).mp row⟩)

def firstAgreement : Prop :=
  ∀ z, possible (g.run w e) z → g.accepted w z.1 z.2.1 →
    ∀ a, z.2.2.2 = some a → x.guarded z.1 (g.writer w z.1 z.2.1) a →
      (∃ b, g.recovered w z.1 z.2.1 z.2.2.1 b) → x.matchesFirst g w z.1 z.2.1 z.2.2.1 a

theorem viaSupport (key : g.key = x.key) (policy : x.Policy g)
    (pub : g.publicVectors) (agreement : x.firstAgreement g w e) :
    x.walletOpen g w e ≤ g.unsupported w + x.guardMiss (g.marginal w) (g.writer w) e := by
  have zero : x.mismatch g w e = 0 := by
    apply prEvent_eq_zero_of_forall_mem_support
    rintro z hz ⟨acc,row,a,found,ok,no⟩
    exact no (agreement z hz acc a found ok row)
  simpa only [zero,add_zero] using x.supportBound g w e key policy pub

end Provider
end
end CredProofs.DateDomain
