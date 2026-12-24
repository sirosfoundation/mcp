import CredProofs.Paper.Generic.Limits
import CredProofs.Theory.Composition.Privacy

/-! §VI.D, replacement.tex. A single predicate asks for the bit one.
The old authentication relation enforces it on all keys. The new core
checks its own relation exactly, but the member never checks its claim. -/
namespace CredProofs.Theory.Reuse.Separation
open OracleComp ENNReal Model Model.Installation Primitives
open Model.Examples Model.Examples.Separation Lemmas.Probability.Distance

theorem form (n : Bool) : f.WellFormed (request n) :=
  ⟨List.nodup_nil, Function.injective_id, by simp [request],
   fun _ => ⟨fun (i j : Fin 1) _ => Subsingleton.elim i j, trivial⟩⟩

theorem inhabited (b n : Bool) :
    (inst b).eligible true (true,request n) (good b) :=
  ⟨⟨rfl,form n,trivial⟩,by cases b <;> rfl,by simp [request],fun _ => rfl⟩

/-- Every request selects the only signed bit, even for an arbitrary context. -/
theorem one (b : Bool) (k : Bool) (x : Statement f Bool) (w : Witness f (auth b))
    (ok : relation k x w) (i : Fin 1) : w.messages i = true := by
  let j : Fin f.count := (0 : Fin 1)
  have he : f.selected x.2 j (0 : Fin 1) = i := Subsingleton.elim _ _
  rw [← he]
  exact ok.2.2 j

theorem coverage {q : f.Request} (y : (side true).Input q) (ok : (side true).valid y) :
    (side false).valid (prior y) ∧ (side false).selected (side true) q (prior y) y ∧
    sameLaw ((inst false).real ((prior y).issuer,q) (prior y).witness)
      ((inst true).real (y.issuer,q) y.witness) := by
  refine ⟨⟨ok.1,?_,ok.2.2⟩,⟨rfl,fun _ _ => rfl⟩,EvalDistEq.rfl⟩
  exact one true y.key (y.issuer,q) y.witness ok.2 0

theorem undo (u m : Bool) : (u ^^ (u ^^ m)) = m := by
  cases u <;> cases m <;> rfl

theorem binding : c.Binding (fun _ => True) 0 := by
  intro a _
  apply le_of_eq
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro z _ ⟨v,_,ne,eq⟩
  apply ne
  exact (undo z.1 v.1.1).symm.trans ((congrArg (fun t => z.1 ^^ t) eq).trans (undo z.1 v.2.1))

/-- The locally checked value equals the original vector on every valid
    core input, including a submitted layout and arbitrary disclosures. -/
theorem exact_decode (b k u : Bool) (x : CoreInput c Bool Bool 1 1)
    (v : CoreWitness c (auth b) 1) (ok : coreRelation (auth b) k u x v) :
    decode b u x = v := by
  have he : (fun _ : Fin 1 => u ^^ x.commitments 0) = v.messages := by
    funext j
    rw [ok.2.2 0]
    exact (undo u (v.messages (x.positions 0))).trans
      (congrArg v.messages (Subsingleton.elim _ j))
  cases v
  unfold decode
  congr 1

theorem core_complete : (inst true).coreComplete 0 := by
  intro k u x v _ _ ok
  apply le_of_eq
  apply (prEvent_eq_zero_iff _ _).mpr
  intro y hy fail
  have h : y = ((),some ()) := eq_of_mem_support_pure ((),some ()) hy
  subst y
  apply fail
  refine ⟨(),rfl,?_⟩
  change coreRelation (auth true) k u x (decode true u x)
  rw [exact_decode true k u x v ok]
  exact ok

theorem core_private : (inst true).corePrivate (coreSim true) 0 :=
  fun _ _ _ _ _ _ _ => le_of_eq (distance_self _)

/-- The reader runs the known writer on exactly the original setup and tape. -/
theorem read_back (g : Challenge) (read : g.Public → g.Output → g.Witness)
    (correct : ∀ h z, g.accepts h z → g.valid h z (read h z)) :
    g.Knowledge (unrestricted g) 0 := by
  intro T t p _
  refine ⟨fun h r => pure (some (read h (p h r))),trivial,le_of_eq ?_⟩
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro z hz ⟨yes,no⟩
  simp only [Challenge.run,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,r,_,_,rfl,rfl⟩ := hz
  exact no ⟨_,rfl,correct h (p h r) yes⟩

theorem component_zero : component.Knowledge (unrestricted _) 0 := by
  apply read_back component (fun _ z => decode true z.1 z.2.1)
  rintro _ _ ⟨_,_,_,ok⟩
  exact ok

theorem old_zero : (whole false).Knowledge (unrestricted _) 0 := by
  apply read_back (whole false) (fun _ _ => good false)
  rintro h z ⟨_,⟨_,_,ok⟩,_⟩
  refine ⟨rfl,?_,fun _ => rfl⟩
  intro d hd
  let v := decode false h.1 (coreInput z.1 z.2.1)
  have old : v.messages 0 = true := ok.1
  have eq : v.messages d.1 = d.2 := ok.2.1 d hd
  exact old.symm.trans ((congrArg v.messages (Subsingleton.elim 0 d.1)).trans eq)

/-- This one submission is accepted at every public setup.
    There is no witness at its chosen issuer, regardless of the reader. -/
theorem accepted (h : (whole true).Public) :
    (whole true).accepts h (submit h ()) ∧
    ¬ ∃ w, (whole true).valid h (submit h ()) w := by
  constructor
  · refine ⟨⟨rfl,form true,trivial⟩,⟨(),rfl,?_,?_,?_⟩,fun _ => ⟨(),rfl,trivial⟩⟩
    · exact undo h.1 false
    · intro d hd
      cases hd
    · intro _
      exact congrArg (fun m => c.commit h.1 m ()) (undo h.1 false).symm
  · rintro ⟨w,ok⟩
    have e : w.messages 0 = false := ok.1
    exact Bool.noConfusion (e.symm.trans (one true false (false,request true) w ok 0))

theorem miss_one (e : (whole true).Reader Unit) :
    (whole true).miss (pure ()) submit e = 1 := by
  apply (prEvent_eq_one_iff _ _).mpr
  intro z hz
  simp only [Challenge.run,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,⟨⟩,_,_,_,rfl⟩ := hz
  exact ⟨(accepted h).1,fun ⟨w,_,v⟩ => (accepted h).2 ⟨w,v⟩⟩

theorem failure (ε : Cost) (lt : ε < 1) :
    ¬ (whole true).Knowledge (unrestricted _) ε := by
  intro all
  obtain ⟨e,_,bound⟩ := all Unit (pure ()) submit trivial
  rw [miss_one e] at bound
  exact (not_le_of_gt lt) bound

/-- The only random choice in a valid view is the visible setup bit.
    The committed bit is forced to one by the predicate relation. -/
def outcome (b u : Bool) : (inst b).View :=
  ((u,(),fun _ => ()),(fun _ => c.commit u true ()),some (),fun _ => some ())

theorem view (b k : Bool) (x : Statement f Bool) (w : Witness f (auth b))
    (ok : (inst b).eligible k x w) :
    (inst b).real x w = (fair >>= fun u => pure (outcome b u)) := by
  let answer := Fin.cases (motive := fun _ : Fin 1 => Option Unit)
    (some ()) (fun i => Fin.elim0 i)
  have he : answer = fun _ => some () := by
    funext j
    fin_cases j
    rfl
  let C := fun (u : Bool) (j : Fin 1) => c.commit u (w.messages (x.2.positions j)) ()
  have hc : C = fun u _ => c.commit u true () := by
    funext u j
    unfold C
    rw [one b k x w ok.2]
  change (fair >>= fun u => pure ((u,(),fun _ => ()),C u,some (),answer)
    : Law (inst b).View) = _
  rw [hc,he]
  rfl

theorem accurate (b : Bool) : (inst b).Accurate (sim b) 0 := by
  intro k x w h
  rw [view b k x w h]
  exact le_of_eq (distance_self _)

theorem setup (b : Bool) : (inst b).honestSetup (sim b) :=
  Composition.Privacy.setup_correct (inst b) true (coreSim b)
    {setup := pure (fun _ => ()), run := fun _ _ _ => pure (fun _ => some ())}

theorem reliable (b : Bool) : (inst b).Reliable 0 := by
  intro k x w h
  unfold Installation.failure
  rw [view b k x w h]
  apply le_of_eq
  apply (prEvent_eq_zero_iff _ _).mpr
  intro z hz no
  obtain ⟨u,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  have ez := eq_of_mem_support_pure _ hz
  subst z
  apply no
  refine ⟨h.1,⟨(),rfl,?_⟩,fun _ => ⟨(),rfl,trivial⟩⟩
  let inp := coreInput x (outcome b u).2.1
  let v : CoreWitness c (auth b) 1 := ⟨w.messages, w.credential, fun _ => ()⟩
  have hv : coreRelation (auth b) k u inp v := by
    refine ⟨h.2.1,h.2.2.1,?_⟩
    intro j
    exact congrArg (fun m => c.commit u m ()) (one b k x w h.2 (x.2.positions j)).symm
  change coreRelation (auth b) k u inp (decode b u inp)
  rw [exact_decode b k u inp v hv]
  exact hv

/-- §VI.D. All honest guarantees and the component reader hold on the
    very installations on which the joint knowledge bound fails. -/
theorem knowledgeSeparation : Paper.«Prop».knowledgeSeparation :=
  ⟨fun n => ⟨inhabited false n,inhabited true n⟩,fun _ => coverage,binding,
    fun b => ⟨reliable b,setup b,accurate b⟩,old_zero,core_complete,core_private,
    component_zero,accepted,miss_one,failure⟩

end CredProofs.Theory.Reuse.Separation
