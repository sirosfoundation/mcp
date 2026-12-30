import CredProofs.Theory.Append.Separation
import CredProofs.Theory.Append.Suite
import CredProofs.Theory.Append.Logged

/-! §IV.E. Closed tests on an empty family, shared and previously unused
coordinates, and a stateful refusal followed by an adaptive signing request.
These fixtures have no signature-security or commitment-hiding claim. -/
namespace CredProofs.Theory.Append.Regression
open OracleComp Model Model.Installation Primitives
open Model.Examples Model.Examples.More

def emptyFamily : Family c 1 1 := ⟨Unit,0,Fin.elim0⟩
def noneYet : emptyFamily.Members := fun i => Fin.elim0 i
def first : Addition emptyFamily := ⟨d.rule,d.system⟩

theorem emptyKnowledge :
    (first.family.game (first.members noneYet)).Knowledge (unrestricted _) 0 := by
  have zero : (emptyFamily.game noneYet).Knowledge (unrestricted _) 0 :=
    Reuse.Separation.read_back _ (fun _ _ i => Fin.elim0 i) fun _ _ _ i => Fin.elim0 i
  have h := Suite.appendKnowledge first noneYet (unrestricted _) (unrestricted _)
    (unrestricted _) 0 0
    (fun _ _ _ _ => ⟨fun i => by fin_cases i <;> trivial,fun _ _ => trivial⟩) zero
    Finite.star_zero
  simpa only [add_zero] using h

theorem sharedSlot :
    (d.blocks old.members).wired ∧
    d.family.selected request (0 : Fin 2) (0 : Fin 1) =
      d.family.selected request (1 : Fin 2) (0 : Fin 1) ∧
    (enlarged.openedTrial id).Knowledge (unrestricted _) 0 :=
  ⟨Suite.appendBlocks_wired d old.members,rfl,Finite.installed_zero⟩

def bitRule : Predicate c.Message Unit 2 :=
  ⟨1,Unit,Unit,fun _ _ _ => True,fun _ _ v _ => (v 0).2 = true⟩

def two : Family c 2 2 := ⟨Unit,1,fun _ => bitRule⟩

def extra : Addition two where
  rule := bitRule
  system := {
    Parameter := Bool
    Proof := Unit
    setup := fair
    prove := fun _ _ _ _ => pure (some ())
    check := fun _ _ _ x _ => (x.chosen (0 : Fin 1)).2 = true }

def firstOnly : two.Members := fun _ => {
  Parameter := Bool
  Proof := Unit
  setup := fair
  prove := fun _ _ _ _ => pure (some ())
  check := fun _ _ _ x _ => (x.chosen (0 : Fin 1)).2 = true }
def bothSlots : extra.family.Request :=
  ⟨[],id,(),Fin.cases (motive := fun i => Fin (extra.family.member i).arity → Fin 2)
    (fun _ => 1) (fun _ _ => 0),
    Fin.cases (motive := fun i => (extra.family.member i).Input) () (fun _ => ())⟩

theorem previouslyUnused :
    extra.family.WellFormed bothSlots ∧
    (∀ i j, (extra.prior bothSlots).slots i j ≠ 1) ∧
    (extra.blocks firstOnly).wired ∧
    ∀ C : Fin 2 → c.Word,
      let q := extra.prior bothSlots
      let x := (extra.atRequest bothSlots).question q C
      x.chosen (0 : Fin 1) = C 1 ∧ x.all = C ∧ x.indices (0 : Fin 1) = 1 := by
  refine ⟨⟨List.nodup_nil,Function.injective_id,?_,?_⟩,?_,Suite.appendBlocks_wired _ _,
    fun _ => ⟨rfl,rfl,rfl⟩⟩
  · intro j hd
    cases hd
  · intro i
    change Fin 2 at i
    fin_cases i <;> exact ⟨fun (j k : Fin 1) _ => Subsingleton.elim j k,trivial⟩
  · intro i j
    exact (by decide : (0 : Fin 2) ≠ 1)

def signer : Authentication c.Message Bool 1 where
  Key := Bool
  Credential := Unit
  Record := Fin 1 → c.Message
  registered i k := i = k
  auth _ m _ := (m 0).1 = true
  State := Bool
  generate := pure (true,false)
  sign _ b m := pure (if b && (m 0).1 then some () else none,true)
  matchRecord _ row m _ := row = m

def nonceRule : Predicate c.Message Bool 1 :=
  ⟨1,Unit,Unit,fun _ _ _ => True,fun _ _ v _ => (v 0).1 = true⟩

def one : Family c 1 1 := ⟨Bool,1,fun _ => nonceRule⟩

def entry : Installation one signer where
  contextOK _ _ := True
  members _ := {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove := fun _ _ _ _ => pure (some ())
    check := fun _ _ u x _ => (u ^^ (x.chosen (0 : Fin 1)).1) = true }
  core := {
    Parameter := Unit
    Proof := Unit
    setup := pure ()
    prove := fun _ _ _ _ => pure (some ())
    check := fun _ _ u x _ => (u ^^ (x.commitments 0).1) = true }

def next : Addition one where
  rule := ⟨1,Unit,Unit,fun _ _ _ => True,fun _ _ v _ => (v 0).2 = true⟩
  system := {
    Parameter := Bool
    Proof := Unit
    setup := fair
    prove := fun _ _ _ _ => pure (some ())
    check := fun _ _ _ x _ => (x.chosen (0 : Fin 1)).2 = true }

def issuer : Early entry := ⟨Bool,id,Equiv.refl _,fun _ _ => true,fair,fun q n => q.context = n⟩
def asked : Fin 1 → c.Message := fun _ => (true,true)
def askedAt (n : Bool) : next.family.Request := ⟨[],id,n,fun _ _ => 0,
  Fin.cases (motive := fun i => (next.family.member i).Input) () (fun _ => ())⟩

def retry : (next.issued issuer).Wallet Bool 2 where
  beginAt _ := pure (.inr (asked,fun a =>
    pure (if a.isSome then .inl false else .inr (asked,fun b => pure b.isSome))))
  present h _ t n := (askedAt n,(fun _ => c.commit h.1 (true,true) ()),
    if t then some () else none,
    Fin.cases (motive := fun i => Option ((next.install entry).members i).Proof)
      (some ()) (fun _ => some ()))

def idle : (next.issued issuer).Wallet Bool 0 where
  beginAt _ := pure false
  present := retry.present

theorem signingRefusal :
    (next.issued issuer).earlyRun retry =
      (do return ((true,true,← fair),[asked])) := by
  simp only [Early.earlyRun,retry,interact,Early.step,Addition.issued,issuer,signer,
    pure_bind, Bool.true_and,Bool.false_and,ite_true, Bool.false_eq_true,ite_false,
    Option.isSome_none,List.nil_append]
  rfl

theorem withRetry :
    issuer.earlyRun (next.projectWallet issuer retry) =ᵈ
      (do let h ← fair
          return ((true,(h,true),← fair),[asked])) := by
  refine (Wallet.start_law next issuer retry).trans ?_
  rw [signingRefusal]
  simp only [pure_bind,bind_assoc]
  exact EvalDistEq.rfl

theorem zeroCap :
    issuer.earlyRun (next.projectWallet issuer idle) =ᵈ
      (do let h ← fair
          return ((true,(h,false),← fair),[])) := by
  refine (Wallet.start_law next issuer idle).trans ?_
  simp only [Early.earlyRun,idle,interact,Addition.issued,issuer,signer,
    next,pure_bind,bind_assoc]
  exact EvalDistEq.rfl

theorem fresh (h : (next.install entry).Parameters) (n : Bool) :
    (next.issued issuer).accepted retry h (true,true,n) ∧
    ¬ (next.issued issuer).nonceOK
      ((next.issued issuer).writer retry h (true,true,n)).1.2 (!n) := by
  have inv : (h.1 ^^ (c.commit h.1 (true,true) ()).1) = true :=
    congrArg Prod.fst (Finite.decode h.1 (true,true))
  refine ⟨⟨rfl,⟨rfl,?_,trivial⟩,⟨(),rfl,inv⟩,?_⟩,?_⟩
  · refine ⟨List.nodup_nil,Function.injective_id,?_,?_⟩
    · intro _ hd
      cases hd
    · intro i
      change Fin 2 at i
      fin_cases i <;> exact ⟨fun (j k : Fin 1) _ => Subsingleton.elim j k,trivial⟩
  · intro i
    change Fin 2 at i
    fin_cases i
    · exact ⟨(),rfl,rfl⟩
    · exact ⟨(),rfl,inv⟩
  · change n ≠ !n
    cases n <;> decide

def earlierReader : issuer.Extract (next.system.Parameter × Bool) :=
  fun _ _ => pure (some (⟨asked,(),fun _ => ()⟩,fun _ => ()))

theorem earlierMiss : issuer.miss (next.projectWallet issuer retry) earlierReader = 0 := by
  unfold Early.miss probability Early.run
  apply (prEvent_eq_zero_iff _ _).mpr
  rintro z hz ⟨_,bad⟩
  simp only [earlierReader,mem_support_bind_iff,mem_support_pure_iff] at hz
  obtain ⟨h,_,y,hy,_,rfl,rfl⟩ := hz
  rw [support_eq_of_evalDistEq withRetry] at hy
  simp only [mem_support_bind_iff,mem_support_pure_iff] at hy
  obtain ⟨x,_,n,_,rfl⟩ := hy
  refine bad ⟨_,rfl,⟨⟨rfl,?_,fun _ => rfl⟩,rfl⟩,List.mem_singleton_self _⟩
  intro _ hd
  cases hd

theorem actualTransfer :
    ∃ e, (next.issued issuer).unsupported retry ≤ (next.issued issuer).miss retry e ∧
      (next.issued issuer).miss retry e = 0 := by
  have star : next.star.Knowledge (unrestricted _) 0 := by
    apply Reuse.Separation.read_back next.star (fun _ z =>
      ⟨fun j => Finite.inverse z.1 (z.2.1.chosen j),fun _ => (),()⟩)
    rintro _ z ⟨_,_,_,ok⟩
    exact ⟨ok,fun j => Finite.open_word z.1 (z.2.1.chosen j)⟩
  have pub : issuer.publicVectors := ⟨fun _ _ _ => rfl,fun _ _ _ _ => eq_comm⟩
  obtain ⟨e,_,sub,le⟩ := Logged.appendIssuedRecovery next issuer Bool 2 retry
    (fun _ => True) (fun _ => True) earlierReader (unrestricted _) (fun _ => True)
    0 0 pub trivial (fun _ _ => ⟨trivial,fun _ _ => ⟨trivial,trivial⟩⟩) star Finite.perfect
  rw [earlierMiss,add_zero,add_zero] at le
  exact ⟨e,sub,le.antisymm bot_le⟩

end CredProofs.Theory.Append.Regression
