import Audit.Sanity.PairTest
import Audit.Sanity.Issuers
import VCVio.EvalDist.MeasureTVDist.Bind

/- Finite premise witnesses for §VII.C–D. The prefix makes a direct signing
   query. It submits the actual success bit and only a success can pass.
   Replay scores the corresponding row. These are service tests, not BLS. -/
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives CredProofs.Schemes
open OracleComp
noncomputable section
namespace Sanity.Rows
set_option maxHeartbeats 1800000
abbrev Word := Fin 2
def o (n : Nat) : Oracle (Fin n) Word := ⟨inferInstance,ProbComp.uniformFin 1⟩
def budget : Counts := ⟨1,0,0,1,1,0⟩

variable {K I R Out Sig Aux : Type} {n q : Nat}
    (reg : Provider K I R Out Sig Aux) (key : K) (m : R) (ask : Fin q → Option (Fin n))

def initial (n : Nat) (a : Option Sig) : Phase (Fin n) Word I Bool R :=
  ⟨reg.publish key,a.isSome,fun _ => none,(if a.isSome then [m] else []).map id⟩

def game : Replay (Fin n) Word (o n) where
  Issuer := I
  State := Bool
  Row := R
  Nonce := Unit
  Tape := Unit
  Packet := Bool
  Local := Unit
  Evidence := Unit
  M := n
  q := q
  first := initial reg key m n <$> reg.sign key m
  issued pk row := ∃ k, reg.publish k = pk ∧ ∃ a, possible (reg.sign k row) (some a)
  fresh := pure ()
  coins _ _ _ := pure ()
  ask _ _ _ _ j _ := ask j
  submit _ a _ _ _ := a
  address _ i := i
  announced _ _ := ()
  transcript _ _ := ()
  binds _ _ _ := True
  structureOK _ _ a := a = true
  verify _ _ _ _ := True
  compatible _ a b := a ≠ b
  explains _ row a _ := row = m ∧ a = true

instance : Fintype (game reg key m ask).Nonce := inferInstanceAs (Fintype Unit)

def reader : (game reg key m ask).Reader where
  Part _ := Unit
  localRead _ _ _ _ _ := some ()
  assemble _ _ _ _ := some ()
  issuerEvent _ := False
  localEvent _ := False

theorem layout (cells a : Nat) (ha : 1 ≤ a) :
    (game reg key m ask).layout ⟨cells,a,1,1⟩ := by
  refine ⟨⟨by simp [Word],?_⟩,by change 0 < Fintype.card Unit; decide,?_,?_,?_,?_,?_,
    fun _ _ h => h rfl,fun _ _ _ _ => rfl⟩
  · intro w
    change probability (ProbComp.uniformFin 1) (· = w) = _
    unfold probability
    rw [ProbComp.prEvent_uniformFin]
    norm_num [Finset.filter_eq',Word]
  · intro u
    classical
    change probability (pure ()) (· = (u : Unit)) = ((Fintype.card Unit : Cost))⁻¹
    simp
    rfl
  · intro z hz
    change z ∈ support (initial reg key m n <$> reg.sign key m) at hz
    rw [support_map] at hz
    obtain ⟨v,hv,rfl⟩ := hz
    refine ⟨⟨[],Nat.zero_le _,fun _ h => by contradiction⟩,?_⟩
    intro l hl
    change l ∈ (if v.isSome then [m] else []).map id at hl
    cases v with
    | none => contradiction
    | some a =>
      cases (List.mem_singleton.mp (show l ∈ [m] from hl))
      exact ⟨key,rfl,a,hv⟩
  · exact fun _ => ⟨[()],ha,fun _ _ => List.mem_singleton_self _⟩
  · exact fun u => ⟨[u],le_rfl,fun _ ⟨_,h⟩ => List.mem_singleton.mpr h⟩
  · exact fun _ w => ⟨[w],le_rfl,fun _ h => List.mem_singleton.mpr (not_not.mp h).symm⟩

def ctx (a : Option Sig) : (game reg key m ask).Context := (initial reg key m n a,(),())

theorem contexts (x : (game reg key m ask).Context)
    (hx : possible (game reg key m ask).contexts x) : ∃ a, x = ctx reg key m ask a := by
  unfold possible Replay.contexts at hx
  obtain ⟨z,hz,hx⟩ := (mem_support_bind_iff _ _ _).mp hx
  change z ∈ support (initial reg key m n <$> reg.sign key m) at hz
  rw [support_map] at hz
  obtain ⟨v,_,rfl⟩ := hz
  exact ⟨v,OracleComp.eq_of_mem_support_pure _ hx⟩

theorem resolves : (game reg key m ask).resolves (reader reg key m ask) PairTest.other := by
  intro z hz ha _
  unfold possible Replay.trials at hz
  obtain ⟨x,hx,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨v,rfl⟩ := contexts reg key m ask x hx
  obtain ⟨w,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  obtain ⟨t,_,hz⟩ := (mem_support_bind_iff _ _ _).mp hz
  cases (OracleComp.eq_of_mem_support_pure _ (y := z) hz)
  have yes : v.isSome = true := ha.1
  left
  refine ⟨(),rfl,m,?_,rfl,yes⟩
  change m ∈ (if v.isSome then [m] else []).map id
  simp [yes]

def three : Fin 0 → Option (Fin 3) := Fin.elim0
def four : Fin 4 → Option (Fin 4) := some

theorem threeOK : (game reg key m three).faithful := by
  intro x hx words
  obtain ⟨v,rfl⟩ := contexts reg key m three x hx
  refine ⟨⟨Set.toFinite _,fun _ _ h => by contradiction⟩,?_,?_,?_⟩
  · intro i; change Fin 3 at i; fin_cases i <;> rfl
  · intro a j _ hh
    change Fin 3 at j
    have eq : a = j := by
      have h := hh.1
      have he : ((game reg key m three).run (ctx reg key m three v) words).2.1 j = some j :=
        by fin_cases j <;> rfl
      rw [he] at h
      exact (Option.some.inj h).symm
    subst a; fin_cases j <;> rfl
  · intro j w _
    change Fin 3 at j; fin_cases j <;> rfl

theorem fourOK : (game reg key m four).faithful := by
  intro x hx words
  obtain ⟨v,rfl⟩ := contexts reg key m four x hx
  refine ⟨⟨Set.toFinite _,fun _ _ h => by contradiction⟩,?_,?_,?_⟩
  · intro i; change Fin 4 at i; fin_cases i <;> rfl
  · intro a j _ hh
    change Fin 8 at j
    have eq : a = (⟨j.val % 4, Nat.mod_lt _ (by decide)⟩ : Fin 4) := by
      have h := hh.1
      have he : ((game reg key m four).run (ctx reg key m four v) words).2.1 j =
          some (⟨j.val % 4,Nat.mod_lt _ (by decide)⟩ : Fin 4) :=
        by fin_cases j <;> rfl
      rw [he] at h
      exact (Option.some.inj h).symm
    subst a; fin_cases j
    all_goals try rfl
    · exact False.elim (hh.2 (0 : Fin 8) (by change (0 : Fin 8) < 4; decide) hh.1)
    · exact False.elim (hh.2 (1 : Fin 8) (by change (1 : Fin 8) < 5; decide) hh.1)
    · exact False.elim (hh.2 (2 : Fin 8) (by change (2 : Fin 8) < 6; decide) hh.1)
    · exact False.elim (hh.2 (3 : Fin 8) (by change (3 : Fin 8) < 7; decide) hh.1)
  · intro j w _
    change Fin 8 at j; fin_cases j <;> rfl

def shell (n : Nat) (R Sig : Type) : Service (o n) :=
  ⟨1,R,R,Unit,Sig,Unit,Unit,fun q => pure (q,()),fun _ => true,
   fun _ => pure none,fun _ _ _ _ t => pure ((),t)⟩

def initialClient (port : Fin 4 → Fin n) : Installation (game reg key m ask) where
  Key := K
  Aux := Aux
  Bare := Unit
  Out := Out
  keys := pure key
  base := shell n R Sig
  registration := reg
  admission _ _ := true
  showAt _ _ _ _ _ t := pure ((),t)
  row := id
  depth := 1
  plan _ := pure (.inr (.direct m,fun reply => pure (match reply with
    | .inl a => a.isSome
    | _ => false)))
  port := ⟨1,Unit,pure (),id,fun _ => id,fun _ => port⟩
  controller _ := pure (.inr (.direct m,fun reply => pure (match reply with
    | .signed a => a.isSome
    | _ => false)))
  judge _ z _ := z.2
  halted := false
  nonce := id
  strip _ := ()
  released := some
  request := id
  notice _ _ _ _ t := pure ((),t)
  count _ _ _ _ := 0
  report _ _ _ _ := none
  provider := pure ⟨key,0,0,[],none⟩

def client (port : Fin 4 → Fin n) (p : Profile) : Installation (game reg key m ask) :=
  let x := initialClient reg key m ask port
  {x with provider := x.switched p budget PairTest.other}

theorem survives (port : Fin 4 → Fin n) (p : Profile) :
    (client reg key m ask port p).survives p budget (reader reg key m ask) PairTest.other :=
  ⟨fun _ _ _ h => h,fun _ _ _ _ _ _ h => False.elim h⟩

theorem shows (port : Fin 4 → Fin n) (p : Profile) (r : Nat)
    (split : ∀ q : R, ∃ d : Law Sig,
      sameLaw (reg.sign key q) (do
        if ← reg.ready then return some (← d) else return none) ∧
      distance (some <$> d) (reg.sign key q) ≤ p.lazyRate r) :
    (client reg key m ask port p).shows p budget r := by
  intro k hk
  change K at k
  cases (OracleComp.eq_of_mem_support_pure key (y := k) hk)
  refine ⟨?_,fun _ _ _ _ _ _ => Nat.zero_le _,?_⟩
  · intro _ _ _ _ _ _ _ t _ out ho
    cases (OracleComp.eq_of_mem_support_pure ((),t) (y := out) ho)
    exact ⟨⟨Set.toFinite _,fun _ _ h => h⟩,[],Nat.zero_le _,fun i h hh => by
      change (t i).isSome = true at hh
      rw [h] at hh
      contradiction⟩
  · intro _ a _
    refine ⟨fun q _ => split q,?_⟩
    intro _ _ _ _ _ _ _ _ _
    exact (le_of_eq (dd _)).trans zero_le
end Sanity.Rows
