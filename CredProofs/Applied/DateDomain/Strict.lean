import CredProofs.Applied.DateDomain.Separation

/-! The additional upper bound filters an actual valid pair. We also check
that the native local verifier rejects an out-of-range direct submission
under a nonzero message generator. No assertion about every transcript. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

open Schemes Security.Predicates

theorem Window.inRange (w : Window r G) (k : w.Seed) (u : G × G) (C : Fin 2 → G)
    (nonce : ℕ) (m b : ZMod r) (t : w.Tape) (nz : u.1 ≠ 0)
    (yes : w.check k u C nonce (ped u m b) (w.send k u C nonce (ped u m b) m b t)) :
    m.val ≤ w.hi := by
  let β := Date.weights w.n (w.hi - 0)
  let bits := Date.digits w.n (w.hi - 0) (m.val - 0)
  let v : ℕ := ∑ i, β i * (if bits i then 1 else 0)
  have size : w.n+1 = Nat.size (w.hi-0) := (Nat.sub_zero w.hi).symm ▸ w.size
  have bound : v ≤ w.hi := by
    refine le_trans (b := ∑ i, β i) (Finset.sum_le_sum ?_) (by
      unfold β
      rw [Weights.total size,Nat.sub_zero])
    intro i _
    split <;> simp
  have weighted : (∑ i, (β i : ZMod r) * (if bits i then 1 else 0)) = (v : ZMod r) := by
    simp [v,Nat.cast_ite]
  have eq := yes.1.2.2.2
  change ∑ i, (β i : ZMod r) • ((if bits i then (1:ZMod r) else 0) • u.1 +
    Date.openings β b t.1 i • u.2) = m • u.1 + b • u.2 - ((0 : ℕ) : ZMod r) • u.1 at eq
  have last : (β (Fin.last w.n) : ZMod r) ≠ 0 := w.nonzero
  simp only [smul_add,← mul_smul,Finset.sum_add_distrib,← Finset.sum_smul,
    weighted,Interval.filling β b t.1 last,Nat.cast_zero,zero_smul,sub_zero] at eq
  have e : (v : ZMod r) = m := (smul_left_injective (ZMod r) nz) (add_right_cancel eq)
  rw [← e,ZMod.val_cast_of_lt (lt_of_le_of_lt bound w.fits)]
  exact bound

namespace Provider
variable {s : Plan r G} (x : Provider s) (n : ℕ)
open Plan

def witness (b : ZMod r) (σ : x.auth.Credential) : Witness s.d.family x.auth :=
  ⟨values 0 b,σ,Fin.cases (motive := fun i => (s.d.family.member i).Auxiliary)
    () (fun _ => ())⟩

theorem restricts (registered : x.auth.registered () (x.key ()))
    (σ τ : x.auth.Credential)
    (first : x.auth.auth (x.key ()) (values 0 0) σ)
    (second : x.auth.auth (x.key ()) (values 0 (s.span.hi : ZMod r)) τ) :
    let q := s.request n
    let late := x.witness (s.span.hi : ZMod r) τ
    x.plus.eligible (x.key ()) ((),q) (x.witness 0 σ) ∧
    x.old.eligible (x.key ()) ((),s.d.prior q) (s.d.before late) ∧
    ¬ x.plus.eligible (x.key ()) ((),q) late := by
  refine ⟨⟨⟨registered,s.form n,trivial⟩,first,?_,?_⟩,
    ⟨⟨registered,Theory.Append.Projection.form s.d (s.form n),trivial⟩,second,?_,?_⟩,?_⟩
  · intro j hj
    cases hj
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact (show (0:ZMod r).val ≤ s.limit.hi by simp)
    · exact le_rfl
  · intro j hj
    cases hj
  · intro i
    change Fin 1 at i
    fin_cases i
    exact (show (0:ZMod r).val ≤ (s.span.hi:ZMod r).val by simp)
  · intro ok
    have le : (s.span.hi:ZMod r).val ≤ s.limit.hi := ok.2.2.2 (0:Fin 2)
    rw [ZMod.val_cast_of_lt s.span.fits] at le
    exact s.strict.not_ge le

/-- An actual verifier difference for the same packet before and after the
addition. Only the original core acceptance is a provider hypothesis. -/
theorem later (h : x.plus.Parameters) (v : s.Tape)
    (body : x.plus.Parameters → s.Tape → Option x.core.Proof)
    (registered : x.auth.registered () (x.key ())) (nz : (h.1 : G × G).1 ≠ 0)
    (core : x.core.accepts (x.key ()) h.2.1 h.1
      (coreInput ((),s.d.prior (s.request n)) (points h.1 0 (s.span.hi:ZMod r) v.1)) (body h v)) :
    let z := s.submit x n 0 (s.span.hi:ZMod r) body h v
    x.earlier.accepts (s.d.keepSetup x.old h) (s.d.keepSubmission x.old z) ∧
    ¬ x.extended.accepts h z := by
  let b := (s.span.hi : ZMod r)
  let C := points h.1 0 b v.1
  have eq : b.val = s.span.hi := ZMod.val_cast_of_lt s.span.fits
  refine ⟨⟨⟨registered,Theory.Append.Projection.form s.d (s.form n),trivial⟩,core,?_⟩,?_⟩
  · intro i
    change Fin 1 at i
    fin_cases i
    exact ⟨_,rfl,s.span.comparison (h.2.2 (1:Fin 2)) h.1 C n 0 b (v.1 0) (v.1 1)
      v.2.1 eq.le (by simp)⟩
  · intro ok
    obtain ⟨p,hp,acc⟩ := ok.2.2 (0:Fin 2)
    have ep : some (s.limit.send (h.2.2 (0:Fin 2)) h.1 C n (C 1) b (v.1 1) v.2.2) = some p := hp
    cases ep
    have le := s.limit.inRange (h.2.2 (0:Fin 2)) h.1 C n b (v.1 1) v.2.2 nz acc
    exact s.strict.not_ge (eq ▸ le)

theorem inTime (h : x.plus.Parameters) (v : s.Tape)
    (body : x.plus.Parameters → s.Tape → Option x.core.Proof)
    (registered : x.auth.registered () (x.key ()))
    (core : x.core.accepts (x.key ()) h.2.1 h.1
      (coreInput ((),s.d.prior (s.request n)) (points h.1 0 (0:ZMod r) v.1)) (body h v)) :
    x.extended.accepts h (s.submit x n 0 0 body h v) := by
  let C := points h.1 0 (0:ZMod r) v.1
  refine ⟨⟨registered,s.form n,trivial⟩,core,?_⟩
  intro i
  change Fin 2 at i
  fin_cases i
  · exact ⟨_,rfl,s.limit.accepts (h.2.2 (0:Fin 2)) h.1 C n (C 1)
      0 (v.1 1) v.2.2 rfl (by simp)⟩
  · exact ⟨_,rfl,s.span.comparison (h.2.2 (1:Fin 2)) h.1 C n 0 0 (v.1 0) (v.1 1)
      v.2.1 (by simp) le_rfl⟩

/-- Within the supported box, the actual direct algorithm for the retained
proof verifies exactly on ordered pairs, at every opening and mask. -/
theorem testsOrder (k : s.span.Seed) (u : G × G) (a b : ZMod r) (ρ : Fin 2 → ZMod r)
    (t : s.span.Tape) (nz : u.1 ≠ 0) (ha : a.val ≤ s.span.hi) (hb : b.val ≤ s.span.hi) :
    let C := points u a b ρ
    let V := C 1 - C 0
    s.span.check k u C n V (s.span.send k u C n V (b-a) (ρ 1 - ρ 0) t) ↔ a.val ≤ b.val := by
  let C := points u a b ρ
  have eq : C 1 - C 0 = ped u (b-a) (ρ 1 - ρ 0) := difference u a b _ _
  refine ⟨fun h => ?_,fun h => s.span.comparison k u C n a b _ _ _ hb h⟩
  change s.span.check k u C n (C 1 - C 0) (s.span.send k u C n (C 1 - C 0) _ _ t) at h
  rw [eq] at h
  exact ((square _ s.span.fits).mpr s.safe a b ha hb).mp
    (s.span.inRange k u C n _ _ t nz h)

end Provider
end
end CredProofs.DateDomain
