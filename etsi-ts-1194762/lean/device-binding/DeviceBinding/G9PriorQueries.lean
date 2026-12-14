-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.G9PrefixReplay
import DeviceBinding.AnonymousPrefixBudgetDigest

open OracleComp OracleSpec ENNReal Rewinding
namespace DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
open Star Socket CanonicalFourSlot SharedShaXmd SharedShaReplay
open SharedShaReplay.FourEntry SharedShaReplay.FourEntry.PublicFour AuxiliaryTransfer AuxiliaryCommon AuxiliaryXmd
open SharedShaReplay.ShakeFork AnonymousEnrollment
open scoped Classical
noncomputable section

set_option exponentiation.threshold 1024
set_option maxHeartbeats 1300000
set_option maxRecDepth 8200

/-! The cache at the phase boundary contains exactly the addresses recorded by
the actual client, even when it repeats a query or a signature request fails. -/

variable {A B : Type}

abbrev lazyRead (P : OracleComp RawSHA A) (c : Cache) :=
  runPublic (publicBbsReader P) c

private theorem lazy_bind (P : OracleComp RawSHA A)
    (Q : A → OracleComp RawSHA B) (c : Cache) :
    lazyRead (P >>= Q) c = (lazyRead P c >>= fun a => lazyRead (Q a.1) a.2) := by
  simp only [lazyRead,publicBbsReader,runPublic,simulateQ_bind,StateT.run_bind]

private theorem lazy_read (k : ByteArray) (c : Cache)
    (z : BindingDigest × Cache)
    (ok : z ∈ support (lazyRead (RawSHA.query k) c)) :
    z.2 k = some z.1 ∧ ∀ t, z.2 t = none ↔ c t = none ∧ t ≠ k := by
  simp only [lazyRead,publicBbsReader,simulateQ_spec_query,raw,runPublic,Signing.Table.impl,
    StateT.run] at ok
  cases h : c k with
  | none =>
    rw [h] at ok
    change z ∈ support ((fun d => (d, Function.update c k (some d))) <$> ($ᵗ BindingDigest)) at ok
    rw [support_map] at ok
    obtain ⟨d,_,rfl⟩ := ok
    refine ⟨Function.update_self .., fun t => ?_⟩
    by_cases eq : t = k <;> simp [eq]
  | some d =>
    rw [h] at ok
    change z ∈ support (pure (d,c) : ProbComp _) at ok
    simp at ok
    subst z
    refine ⟨h,fun t => ?_⟩
    by_cases eq : t = k <;> simp [eq,h]

private theorem recorded_cache (P : OracleComp RawSHA A) (c : Cache)
    (log : RawSHA.QueryLog) (q : ℕ) (cost : IsQueryBoundP P (fun _ => True) q)
    (agrees : ∀ t, c t = none ↔ ¬ Prior t log)
    {z : (A × RawSHA.QueryLog) × Cache}
    (ok : z ∈ support (lazyRead (record P log) c)) :
    z.1.2.length ≤ log.length + q ∧ ∀ t, z.2 t = none ↔ ¬ Prior t z.1.2 := by
  induction P using OracleComp.inductionOn generalizing log q c with
  | pure a =>
    simp [record,lazyRead,publicBbsReader,runPublic] at ok
    subst z
    exact ⟨Nat.le_add_right ..,agrees⟩
  | query_bind k next ih =>
    rw [isQueryBoundP_query_bind_iff] at cost
    have pos := cost.1.resolve_left (by simp)
    have step : (recordRead k).run log = (do
      let x ← RawSHA.query k
      pure (x, log ++ [⟨k,x⟩])) := rfl
    simp only [record,simulateQ_bind,simulateQ_spec_query,StateT.run_bind,step,
      bind_assoc,pure_bind] at ok
    rw [lazy_bind,mem_support_bind_iff] at ok
    obtain ⟨a,asked,rest⟩ := ok
    have trace (t) : a.2 t = none ↔ ¬ Prior t (log ++ [⟨k,a.1⟩]) := by
      rw [(lazy_read k c a asked).2 t, agrees]
      constructor
      · rintro ⟨neg,ne⟩ ⟨u,mem,hu⟩
        rcases List.mem_append.mp mem with old | singleton
        · exact neg ⟨u,old,hu⟩
        · rw [List.mem_singleton.mp singleton] at hu
          exact ne hu.symm
      · intro cut
        exact ⟨fun ⟨u,m,e⟩ => cut ⟨u,List.mem_append_left _ m,e⟩,
          fun eq => cut ⟨_,List.mem_append_right _ List.mem_cons_self,eq.symm⟩⟩
    obtain ⟨size,good⟩ := ih a.1 a.2 _ (q-1) (cost.2 _) trace rest
    simp only [List.length_append,List.length_cons,List.length_nil] at size
    exact ⟨by omega,good⟩

/-- A fixed earlier address names at most one digest for this role. The
tail of a device address is allowed to be selected after all queries. -/
def prefixSet (fits : ByteArray → BindingDigest → Prop) (log : RawSHA.QueryLog) :=
  Finset.univ.filter (fun d => ∃ a ∈ log, fits a.1 d)

theorem prefixSet_card (fits : ByteArray → BindingDigest → Prop)
    (unique : ∀ a d e, fits a d → fits a e → d = e) (log : RawSHA.QueryLog) :
    (prefixSet fits log).card ≤ log.length := by
  induction log with
  | nil => simp [prefixSet]
  | cons a xs ih =>
    let S := Finset.univ.filter (fits a.1)
    have one : S.card ≤ 1 := Finset.card_le_one.mpr (fun x hx y hy =>
      unique a.1 x y (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2)
    have sub : prefixSet fits (a :: xs) ⊆ S ∪ prefixSet fits xs := by
      intro d hd
      obtain ⟨u,mem,h⟩ := (Finset.mem_filter.mp hd).2
      rcases List.mem_cons.mp mem with rfl | m
      · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
      · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,u,m,h⟩))
    exact (Finset.card_le_card sub).trans
      ((Finset.card_union_le ..).trans ((Nat.add_le_add one ih).trans_eq (by simp [Nat.add_comm])))

def queried {X : Type} (P : OracleComp RawSHA X) (key : X → ByteArray) :
    OracleComp RawSHA (X × BindingDigest) := do
  let z ← P
  let d ← RawSHA.query (key z)
  pure (z,d)

private theorem queried_at {X : Type} (P : OracleComp RawSHA X) (key : X → ByteArray)
    (c : Cache) {z : (X × BindingDigest) × Cache}
    (seen : z ∈ support (lazyRead (queried P key) c)) :
    z.2 (key z.1.1) = some z.1.2 := by
  unfold queried at seen
  rw [lazy_bind,mem_support_bind_iff] at seen
  obtain ⟨a,_,seen⟩ := seen
  rw [lazy_bind,mem_support_bind_iff] at seen
  obtain ⟨y,hit,last⟩ := seen
  simp [lazyRead,publicBbsReader,runPublic] at last
  subst z
  exact (lazy_read (key a.1) a.2 y hit).1

def FreshHit {Y : A → Type} (key : Saved Y → ByteArray)
    (fits : ByteArray → BindingDigest → Prop) (z : Saved Y × BindingDigest) : Prop :=
  ¬ Prior (key z.1) z.1.2.1 ∧ ∃ a ∈ z.1.2.1, fits a.1 z.2

theorem freshHit_le {Y : A → Type} (P : OracleComp RawSHA A)
    (Q : (a : A) → OracleComp RawSHA (Y a)) (key : Saved Y → ByteArray)
    (fits : ByteArray → BindingDigest → Prop)
    (unique : ∀ a d e, fits a d → fits a e → d = e)
    (p q : ℕ) (early : IsQueryBoundP P (fun _ => True) p)
    (late : ∀ a, IsQueryBoundP (Q a) (fun _ => True) q) :
    Pr{let z ← lazyRead (queried (both P Q) key) (fun _ => none)}[FreshHit key fits z.1] ≤
      ((q+1 : ℕ) : ℝ≥0∞) * ((p : ℝ≥0∞) / (2 ^ 256 : ℝ≥0∞)) := by
  let next := fun x : A × RawSHA.QueryLog =>
    (fun a : Y x.1 => (⟨x.1,x.2,a⟩ : Saved Y)) <$> Q x.1
  have split : queried (both P Q) key = (record P >>= fun x => queried (next x) key) := by
    simp only [queried,both,bind_assoc,pure_bind,next,bind_map_left]
  rw [split,lazy_bind]
  apply prEvent_bind_le_of_forall_le_of_support
  intro x hx
  obtain ⟨len,agree⟩ := recorded_cache P _ [] p early (fun t => by simp [Prior]) hx
  have cost : IsQueryBoundP (queried (next x.1) key) (fun _ => True) (q+1) := by
    apply isQueryBoundP_bind ((isQueryBoundP_map_iff ..).mpr (late x.1.1))
    intro a _
    exact isQueryBoundP_bind ((isQueryBoundP_query_iff _ _ 1).2 (fun _ => Nat.one_pos))
      (fun _ _ => isQueryBoundP_pure _ _ 0)
  let targets := prefixSet fits x.1.2
  have hits := newPrefixDigest_le _ _ (publicBbsReader_budget _ _ cost) x.2 targets
  refine (prEvent_mono_of_support _ _ (fun z => NewPrefixDigest x.2 z.2 targets) ?_).trans
    (hits.trans (mul_le_mul' le_rfl (ENNReal.div_le_div_right (Nat.cast_le.mpr
      ((prefixSet_card fits unique _).trans (by simpa using len))) _)))
  intro z hz h
  have equal : z.1.1.2.1 = x.1.2 := by
    simp only [queried,next,bind_map_left,lazy_bind,mem_support_bind_iff] at hz
    obtain ⟨a,_,y,_,last⟩ := hz
    simp [lazyRead,publicBbsReader,runPublic] at last
    subst z
    rfl
  rcases h with ⟨neg,reg⟩
  rw [equal] at neg reg
  exact ⟨_,_,(agree _).mpr neg,queried_at _ _ _ hz,Finset.mem_filter.mpr ⟨Finset.mem_univ _,reg⟩⟩

end
end DeviceBinding.AcceptedTranscript.G9.PhysicalWire.Joint
