-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.AbstractAssembly

/-! # One successful raw issuance from guarded local returns

First match the actual core extraction to a successfully issued vector.
A plugin may rely on a condition on its signed values. Only after matching
and excluding conflicting openings can we use that promise. Hidden raw
values are identified only by their encoding. -/

namespace Socket.Credential.Disclosure.Abstract.Issuance

open Independent OracleComp OracleSpec ENNReal

variable {F R U G PK A Context Raw : Type} {L N P : ℕ}

abbrev Record (Raw : Type) (L : ℕ) := Fin L → Raw

structure Policy (F PK Raw : Type) (L : ℕ) where
  encode : Raw → F
  allows : PK → Record Raw L → Bool

def Policy.code (p : Policy F PK Raw L) (m : Record Raw L) := p.encode ∘ m

variable (X : Request F PK A Context L N P) (c : Commitment F R U G)
    (p : Policy F PK Raw L)

structure Requirements where
  raw : List (Fin L × Raw)
  visible : X.revealed = raw.map (fun a => (a.1,p.encode a.2))
  domain : Fin P → List F → Prop
  link : ∀ pk m, p.allows pk m = true → ∀ i,
    domain i (List.ofFn (p.code m ∘ X.committed ∘ X.select i))

variable (d : Requirements X p) (u : U) (pk : PK) (v : Fin N → G)

def guard : Fin (P+1) → List F → Prop :=
  Fin.cases (fun _ => True) d.domain

def checked (i : Fin (P+1)) (e : Evidence X R i) : Prop :=
  (∀ j, (X.publicInput i v).2 j = c.apply u (e.1 j).1 (e.1 j).2) ∧
  (guard X p d i (List.ofFn fun j => (e.1 j).1) → Conditions X pk i e.1 e.2)

def Guarded (i : Fin (P+1)) (r : Option (Evidence X R i)) : Prop :=
  ∃ e, r = some e ∧ checked X c p d u pk v i e

theorem gather (r : Readings X R)
    (h : ∀ i, Guarded X c p d u pk v i (r i)) :
    ∃ q, extractAll X r = some q ∧ ∀ i, checked X c p d u pk v i (q i) := by
  have full : ∀ i, (r i).isSome := by
    intro i
    obtain ⟨e,he,_⟩ := h i
    rw [he]
    rfl
  refine ⟨_,by rw [extractAll,dite_eq_left full],?_⟩
  intro i
  obtain ⟨e,he,ok⟩ := h i
  have eq : (r i).get (full i) = e := Option.some.inj ((Option.some_get _).trans he)
  simpa only [eq] using ok

/-- This proposed authentication witness only needs the core reader. -/
def auth (r : Option (Evidence X R 0)) : Option ((Fin L → F) × A) := r.map Prod.snd

def Fresh (log : List (Fin L → F)) (out : Option ((Fin L → F) × A)) : Prop :=
  ∃ m a, out = some (m,a) ∧ X.verify pk m a ∧ m ∉ log

def Reveals (m : Record Raw L) : Prop := ∀ j ∈ d.raw, m j.1 = j.2

def Collision (out : Option (Raw × Raw)) : Prop :=
  ∃ a b, out = some (a,b) ∧ a ≠ b ∧ p.encode a = p.encode b

variable [DecidableEq F]

def lookup (log : List (Record Raw L)) (r : Option (Evidence X R 0)) :=
  (auth X r).bind fun s => log.find? fun m => decide (p.code m = s.1)

theorem matched (log : List (Record Raw L)) (r : Option (Evidence X R 0))
    {m : Fin L → F} {a : A} (candidate : auth X r = some (m,a))
    (ok : X.verify pk m a) :
    Fresh X pk (log.map p.code) (auth X r) ∨
    ∃ raw ∈ log, lookup X p log r = some raw ∧ p.code raw = m := by
  by_cases mem : m ∈ log.map p.code
  · right
    obtain ⟨raw,hin,eq⟩ := List.mem_map.mp mem
    rw [lookup,candidate,Option.bind_some]
    cases h : log.find? (fun v => decide (p.code v = m)) with
    | none =>
      have bad := List.find?_eq_none.mp h raw hin
      simp [eq] at bad
    | some v =>
      have h' := List.find?_some h
      exact ⟨v,List.mem_of_find?_eq_some h,rfl,of_decide_eq_true h'⟩
  · exact .inl ⟨m,a,candidate,ok,mem⟩

theorem no_binding (r : Readings X R) (q : ∀ i, Evidence X R i)
    (ex : extractAll X r = some q) (ok : ∀ i, checked X c p d u pk v i (q i))
    (safe : ¬ Win c u (compareOpenings X r)) : differences X q = [] := by
  by_contra diff
  let a := (differences X q).head diff
  have mem : a ∈ differences X q := List.head_mem diff
  obtain ⟨i,j,eq,neq⟩ := (mem_differences X q a).mp mem
  apply safe
  refine ⟨a,?_,neq,?_⟩
  · rw [compareOpenings,ex,Option.bind_some,List.head?_eq_some_head diff]
  · rw [← eq]
    exact ((ok 0).1 (X.select i j)).symm.trans ((ok i.succ).1 j)

theorem discharge (q : ∀ i, Evidence X R i) (raw : Record Raw L)
    (ok : ∀ i, checked X c p d u pk v i (q i))
    (admit : p.allows pk raw = true) (eq : p.code raw = (q 0).2.1)
    (same : differences X q = []) :
    ∀ i, Local X c u pk i v (q i).1 (q i).2 := by
  intro i
  refine ⟨(ok i).1,(ok i).2 ?_⟩
  cases i using Fin.cases with
  | zero => exact True.intro
  | succ i =>
    have link := d.link pk raw admit i
    have cols := ((ok 0).2 True.intro).2.2
    have h : p.code raw ∘ X.committed ∘ X.select i =
        (fun j => ((q i.succ).1 j).1) := by
      rw [eq]
      funext j
      refine (cols (X.select i j)).symm.trans ?_
      by_contra clash
      let a := ((q 0).1 (X.select i j),(q i.succ).1 j)
      have mem := (mem_differences X q a).mpr ⟨i,j,rfl,clash⟩
      rw [same] at mem
      contradiction
    rw [h] at link
    exact link

variable [DecidableEq Raw]

def badRaw (m : Record Raw L) : Option (Raw × Raw) :=
  (d.raw.find? (fun j => decide (m j.1 ≠ j.2))).map fun j => (m j.1,j.2)

def report (log : List (Record Raw L)) (r : Option (Evidence X R 0)) :=
  (lookup X p log r).bind (badRaw X p d)

omit [DecidableEq F] in
theorem raw_or_collision (m : Record Raw L)
    (visible : ∀ a ∈ X.revealed, p.code m a.1 = a.2) :
    Reveals X p d m ∨ Collision p (badRaw X p d m) := by
  unfold badRaw
  cases h : d.raw.find? (fun j => decide (m j.1 ≠ j.2)) with
  | none =>
    left
    intro j hj
    have ok := List.find?_eq_none.mp h j hj
    simpa using ok
  | some j =>
    have diff := List.find?_some h
    have loc : (j.1,p.encode j.2) ∈ X.revealed := by
      rw [d.visible]
      exact List.mem_map.mpr ⟨j,List.mem_of_find?_eq_some h,rfl⟩
    exact .inr ⟨m j.1,j.2,rfl,of_decide_eq_true diff,visible _ loc⟩

def Explained (log : List (Record Raw L)) (r : Readings X R) : Prop :=
  ∃ raw ∈ log, lookup X p log (r 0) = some raw ∧ p.allows pk raw = true ∧
  Reveals X p d raw ∧ ∃ w b, recover X r = some (w,b) ∧ w.messages = p.code raw ∧
    X.Valid pk w ∧ v = view X c u w b ∧
    ∀ i, Local X c u pk i v (openings X w b i) (X.secrets w i)

/-- The three alternatives are public tests of the exact returns or
experiments using the successful list. No admitted or matching record
is assumed for the given presentation. -/
theorem attribution (log : List (Record Raw L)) (r : Readings X R)
    (logged : ∀ m ∈ log, p.allows pk m = true)
    (ok : ∀ i, Guarded X c p d u pk v i (r i)) :
    Explained X c p d u pk v log r ∨
    Fresh X pk (log.map p.code) (auth X (r 0)) ∨
    Collision p (report X p d log (r 0)) ∨ Win c u (compareOpenings X r) := by
  obtain ⟨q,ex,good⟩ := gather X c p d u pk v r ok
  have candidate : auth X (r 0) = some (q 0).2 := by
    unfold auth
    rw [extractAll] at ex
    split at ex
    next all =>
      obtain rfl := Option.some.inj ex
      exact congrArg (Option.map Prod.snd) (Option.some_get (all 0)).symm
    next => contradiction
  have main := (good 0).2 True.intro
  rcases matched X p pk log _ candidate main.1 with forge | ⟨m,mem,found,enc⟩
  · exact .inr (.inl forge)
  have visible : ∀ a ∈ X.revealed, p.code m a.1 = a.2 := by
    rw [enc]
    exact main.2.1
  rcases raw_or_collision X p d m visible with rawOK | clash
  · by_cases bad : Win c u (compareOpenings X r)
    · exact .inr (.inr (.inr bad))
    have same := no_binding X c p d u pk v r q ex good bad
    have valid := discharge X c p d u pk v q m good (logged m mem) enc same
    obtain ⟨w,b,actual,holds,opens,all⟩ := agreement X c u pk v r q ex valid same
    refine .inl ⟨m,mem,found,logged m mem,rawOK,w,b,actual,?_,holds,opens,all⟩
    rw [recover,ex,Option.map_some] at actual
    have he := congrArg (fun z : X.Witness × (Fin N → R) => z.1.messages)
      (Option.some.inj actual)
    exact he.symm.trans enc.symm
  · right
    right
    left
    rw [report,found,Option.bind_some]
    exact clash

end Socket.Credential.Disclosure.Abstract.Issuance
