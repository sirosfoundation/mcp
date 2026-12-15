-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.SubstitutionKnowledge

/-! # One committed disclosure and one additional relation

Typed specialization of the two calls in Figure 1 of Vision (2025/1981).
The request supplies the public statements and well-formed index sets.
The shared context is a pair, without any assertion about byte encodings.
We use the randomizers at committed positions in the CD witness. The
opening requirement in the CD relation calls for these positions.

The two algorithms below need neither a slot array nor an answer table.
Each proof may package its own independently generated public parameters.
The same shared commitments and typed context are used at each call. -/

namespace Socket.Credential.Disclosure.Single

open Independent OracleComp OracleSpec Request ENNReal

variable {F G PK Cred Context B : Type} {L N : ℕ} {Y : Fin 1 → Type}
  (X : Request F PK Cred Context L N 1)
  (C : X.Core G B) (M : X.Plugins G Y)

abbrev Message (G : Type) (N : ℕ) (B Z : Type) := (Fin N → G) × B × Z

def inject (t : Message G N B (Y 0)) : Layout.Transcript G N (Packages B Y) :=
  (t.1,some (Fin.cons (α := Packages B Y) t.2.1
    (Fin.cons (α := Y) t.2.2 (fun i => Fin.elim0 i))))

def decode (t : Layout.Transcript G N (Packages B Y)) : Option (Message G N B (Y 0)) :=
  t.2.map fun y => (t.1,y 0,y (Fin.succ 0))

theorem decode_inject (t : Message G N B (Y 0)) :
    decode (inject (Y := Y) t) = some t := by
  rfl

def protocol := X.install (fun _ _ => true) C M

variable (g : PedGens G) (pk : PK)

def verify (t : Message G N B (Y 0)) : Prop :=
  let ctx := (X.context,t.1)
  C.check g pk (ctx,t.1) t.2.1 ∧
  (M 0).check g (ctx,t.1 ∘ X.select 0) t.2.2

theorem verify_iff (t : Message G N B (Y 0)) :
    (protocol X C M).accepts g pk (inject t) ↔ verify X C M g pk t := by
  let z := Fin.cons (α := Packages B Y) t.2.1
    (Fin.cons (α := Y) t.2.2 (fun i => Fin.elim0 i))
  have hz : z 0 = t.2.1 := Fin.cons_zero _ _
  have ht : z (Fin.succ 0) = t.2.2 := by
    rfl

  constructor
  · rintro ⟨_,u,eq,h⟩
    change some z = some u at eq
    obtain rfl := Option.some.inj eq
    have a := h 0
    have b := h (Fin.succ 0)
    rw [hz] at a
    rw [ht] at b
    exact ⟨a,b⟩
  · intro ok
    refine ⟨rfl,z,rfl,?_⟩
    intro i
    cases i using Fin.cases with
    | zero => rw [hz]; exact ok.1
    | succ p =>
      have : p = 0 := Subsingleton.elim _ _
      subst p
      rw [ht]
      exact ok.2

/-- Exhaust the accepted packets. No accepting verifier input is
discarded when the event is written with the explicit two proofs. -/
theorem accepts_iff (t : Layout.Transcript G N (Packages B Y)) :
    (protocol X C M).accepts g pk t ↔
      ∃ m : Message G N B (Y 0), t = inject m ∧ verify X C M g pk m := by
  constructor
  · intro h
    obtain ⟨u,eq,_⟩ := h.2
    let m := (t.1,u 0,u (Fin.succ 0))
    have same : t = inject (Y := Y) m := by
      refine Prod.ext rfl (eq.trans (congrArg some ?_))
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ p =>
        have : p = 0 := Subsingleton.elim _ _
        subst p
        rfl
    exact ⟨m,same,(verify_iff X C M g pk m).mp (same ▸ h)⟩
  · rintro ⟨m,rfl,ok⟩
    exact (verify_iff X C M g pk m).mpr ok

variable [Field F] [AddCommGroup G] [Module F G] [SampleableType F]

def present (w : X.Witness) : ProbComp (Message G N B (Y 0)) := do
  let r ← $ᵗ (Fin N → F)
  let m := w.messages ∘ X.committed
  let c := commitments g m r
  let ctx := (X.context,c)
  let openAt := fun j => (m j,r j)
  let piCD ← C.produce g pk (ctx,c) openAt (w.messages,w.credential)
  let piR ← (M 0).produce g (ctx,c ∘ X.select 0) (openAt ∘ X.select 0) (w.aux 0)
  pure (c,piCD,piR)

def simulate : ProbComp (Message G N B (Y 0)) := do
  let r ← $ᵗ (Fin N → F)
  let c := commitments g (0 : Fin N → F) r
  let ctx := (X.context,c)
  let piCD ← C.simulate g pk (ctx,c)
  let piR ← (M 0).simulate g (ctx,c ∘ X.select 0)
  pure (c,piCD,piR)

omit [AddCommGroup G] in
private theorem release (c : Fin N → G)
    (k : ∀ i, ProbComp (Packages B Y i)) :
    Layout.release (Y := Packages B Y) ⟨fun _ => N,fun _ => id,fun _ => true⟩ c k =
    (do
      let cd ← k 0
      let p ← k (Fin.succ 0)
      pure (inject (Y := Y) (c,cd,p))) := by
  simp only [Layout.release, ite_true, packages, map_pure, map_bind]
  rfl

theorem present_eq (w : X.Witness) :
    (protocol X C M).present g pk w = inject <$> present X C M g pk w := by
  simp only [Protocol.present, Layout.present,present,map_bind,map_pure]
  refine congrArg (fun f => ($ᵗ (Fin N → F) : ProbComp _) >>= f) ?_
  funext r
  exact release (commitments g (w.messages ∘ X.committed) r)
    (((protocol X C M).layout g pk).realPackages ((protocol X C M).localProver g pk)
      (w.messages ∘ X.committed) r (X.secrets w) (commitments g (w.messages ∘ X.committed) r))

theorem simulate_eq :
    (protocol X C M).simulate g pk (X.installSimulator C M) = inject <$> simulate X C M g pk := by
  simp only [Protocol.simulate, Layout.simulate,simulate,map_bind,map_pure]
  refine congrArg (fun f => ($ᵗ (Fin N → F) : ProbComp _) >>= f) ?_
  funext r
  exact release (commitments g (0 : Fin N → F) r)
    (((protocol X C M).layout g pk).simPackages
       ((protocol X C M).localSimulator g pk (X.installSimulator C M)) (commitments g (0 : Fin N → F) r))

omit [AddCommGroup G] in
private theorem dist_inject (u v : ProbComp (Message G N B (Y 0))) :
    distance u v ≤ distance (inject (Y := Y) <$> u) (inject (Y := Y) <$> v) := by
  obtain ⟨fallback,_⟩ := support_nonempty u
  let f := fun t => (decode (Y := Y) (B := B) (G := G) (N := N) t).getD fallback
  have inv : (fun x => f (inject (Y := Y) x)) = id := by
    funext x
    simp only [f,decode_inject,Option.getD_some,id_eq]
  have h := distance_map f (inject <$> u) (inject <$> v)
  rwa [Functor.map_map,Functor.map_map,inv,id_map,id_map] at h

/-- Two local losses suffice. There is no rejection of commitments
in this version. All the protocol statements use this same interface. -/
theorem guarantees
    (onto : Function.Surjective fun a : F => a • g.Y1)
    (a b e d : ℝ≥0∞)
    (cd : X.CoreLaws (fun _ _ => true) C g pk a b)
    (rel : X.PluginLaws (fun _ _ => true) M g (fun _ => e) (fun _ => d))
    (w : X.Witness) (valid : X.Valid pk w) :
    Pr{let t ← present X C M g pk w}[¬ verify X C M g pk t] ≤ a + e ∧
      distance (present X C M g pk w) (simulate X C M g pk) ≤ b + d := by
  have h := X.installedGuarantees (fun _ _ => true) C M g pk onto a b _ _ cd rel w valid
  dsimp only at h
  have zero : Pr{let _ ← ($ᵗ (Fin N → F) : ProbComp _)}[true = false] = 0 :=
    (prEvent_eq_zero_iff _ _).mpr (fun _ _ => by decide)
  rw [zero,zero_add,Fin.sum_univ_one,Fin.sum_univ_one] at h
  obtain ⟨ok,priv⟩ := h

  have real := present_eq X C M g pk w
  have sim := simulate_eq X C M g pk
  unfold protocol at real sim
  rw [real,sim] at priv
  rw [real,prEvent_map] at ok
  refine ⟨?_,(dist_inject _ _).trans priv⟩
  exact (prEvent_congr _ _ _ (fun t => not_congr (verify_iff X C M g pk t).symm)).trans_le ok

theorem perfect (each : ∀ i c op u, X.Local g pk i c op u →
    Pr{let y ← (protocol X C M).produce i g pk (X.publicInput i c) op u}[
      (protocol X C M).check i g pk (X.publicInput i c) y] = 1)
    (w : X.Witness) (valid : X.Valid pk w) :
    Pr{let t ← present X C M g pk w}[verify X C M g pk t] = 1 := by
  have h := (protocol X C M).perfect g pk (fun _ => rfl) each w valid
  rw [present_eq,prEvent_map] at h
  exact (prEvent_congr _ _ _ (fun t => (verify_iff X C M g pk t).symm)).trans h

variable {T : Type} [DecidableEq F] [DecidableEq G]

omit [SampleableType F] in
/-- The retained public packet is either absent or precisely the two
proofs and shared commitments being scored. On the success branch,
assembly uses these returns to provide one valid witness and the
opening coins of the commitments in that packet. -/
theorem knowledge (A : Protocol.Prover G PK T N (Packages B Y))
    (read : Protocol.Readers X G T (Packages B Y))
    (setup : ProbComp (PedGens G)) (nz : ∀ h ∈ support setup, h.Y1 ≠ 0) :
    let i := protocol X C M
    let d := i.projected A read
    (Prod.fst <$> d.joint setup =ᵈ d.original setup) ∧
      Pr{let z ← d.joint setup}[∃ t : Message G N B (Y 0),
        z.1.2.2.2.2 = inject t ∧ verify X C M z.1.1 z.1.2.1 t ∧
        ¬ ∃ w b, X.assemble z.1.1 z.1.2.2.2 z.2.1 z.2.2 = some (w,b) ∧
          X.Valid z.1.2.1 w ∧ t.1 = commitments z.1.1 (w.messages ∘ X.committed) b] ≤
      i.localError A read setup 0 + i.localError A read setup (Fin.succ 0) +
        d.bindingAdvantage setup := by
  have law := (protocol X C M).knowledge A read setup nz
  rw [Fin.sum_univ_succ,Fin.sum_univ_one] at law
  refine ⟨law.1,(prEvent_mono _ _ _ ?_).trans law.2⟩
  rintro z ⟨t,eq,ok,miss⟩
  refine ⟨?_,?_⟩
  · rw [eq]
    exact (verify_iff X C M _ _ t).mpr ok
  · rintro ⟨w,b,assembly,h,opening⟩
    rw [eq] at opening
    exact miss ⟨w,b,assembly,h,opening⟩

end Socket.Credential.Disclosure.Single
