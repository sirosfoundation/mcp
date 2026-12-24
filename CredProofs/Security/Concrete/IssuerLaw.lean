import CredProofs.Security.Concrete.Repack

/-! §VII.B–C. Change only the issuer draw before running the service. In particular a supported fixed key and the initial randomized registration use the same controller. -/
namespace CredProofs.Security.Concrete.IssuerLaw
open OracleComp ENNReal Schemes Primitives

open Model
noncomputable section
variable {A W : Type} {o : Oracle A W} {r : Replay A W o}
  (x : Installation r) (keys : Law x.Key) (p : Profile) (b : Counts)
  (sh : W → Law (List W))

def select : Installation r := {x with keys := keys}

theorem single (k : x.Key) (sim : Option (x.service k).Simulation) (n : Nat)
    (j : (x.service k).Journal) (a : (x.service k).Strategy r.State n) :
    (select x keys).single p b k sim n j a = x.single p b k sim n j a := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    conv_lhs => erw [Installation.single.eq_def (select x keys) p b k sim (n+1) j a]
    conv_rhs => rw [Installation.single.eq_def x p b k sim (n+1) j a]
    have eq : (select x keys).single p b k sim n = x.single p b k sim n :=
      funext fun _ => funext fun _ => ih _ _
    dsimp only
    simp only [eq]
    apply OracleComp.bind_congr_of_forall_mem_support
    rintro (v|⟨u,next⟩) _
    · rfl
    · cases u <;> rfl

theorem run (k : x.Key) (a : Option x.Aux) :
    (select x keys).run p b k a = x.run p b k a := by
  unfold Installation.run
  by_cases h : p = Profile.multiple
  · rw [ite_eq_left h,ite_eq_left h]
    rfl
  · rw [ite_eq_right h,ite_eq_right h]
    erw [single x keys p b k (a.map (x.simulation k)) x.depth (x.service k).start (x.plan (x.publish k))]
    rfl

def first := Prod.fst <$> (select x keys).prior p b
def game : Replay A W o := {r with first := first x keys p b}
def setup : Installation (game x keys p b) :=
  Repack.pack (select x keys) (first x keys p b) x.provider

def installed : Installation (game x keys p b) :=
  let raw := setup x keys p b
  {raw with provider := raw.switched p b sh}

local notation "y" => installed x keys p b sh

theorem exact_report : (y).reporter p b sh :=
  (Repack.provider (setup x keys p b) ((setup x keys p b).switched p b sh) p b sh).symm

theorem eager (k : x.Key) : (y).eager p b k = x.eager p b k := by
  have eq : (y).run p b k none = x.run p b k none :=
    (Repack.run (select x keys) (first x keys p b)
      ((setup x keys p b).switched p b sh) p b k none).trans (run x keys p b k none)
  exact congrArg (Functor.map Prod.fst) eq

theorem seen (k : x.Key) (q : x.base.Request) (n : x.base.Nonce) (t : Table A W) :
    (y).live p b k q n t → x.live p b k q n t := by
  rintro ⟨z,h,hz⟩
  rw [eager] at h
  exact ⟨z,h,hz⟩

theorem policy (all : ∀ k, possible keys k → possible x.keys k) (orig : x.policy p b) :
    (y).policy p b := by
  obtain ⟨fit,_,refuse,audit,issued⟩ := orig
  refine ⟨fit,?_,refuse,audit,fun k h => issued k (all k h)⟩
  have eq : Prod.fst <$> (y).prior p b = first x keys p b :=
    Repack.prior (select x keys) _ ((setup x keys p b).switched p b sh) p b
  rw [eq]
  exact EvalDistEq.rfl

theorem shows (order : Nat) (all : ∀ k, possible keys k → possible x.keys k)
    (orig : x.shows p b order) : (y).shows p b order := by
  intro k hk
  obtain ⟨added,cap,prices⟩ := orig k (all k hk)
  refine ⟨fun q h he ok a ha n t live => added q h he ok a ha n t
    (seen x keys p b sh k q n t live),fun q n t live => cap q n t
    (seen x keys p b sh k q n t live),?_⟩
  intro old a ha
  obtain ⟨split,law⟩ := prices old a ha
  exact ⟨split,fun q h he ok u hu n t live => law q h he ok u hu n t
    (seen x keys p b sh k q n t live)⟩

theorem survives (all : ∀ k, possible keys k → possible x.keys k) (e : r.Reader) (orig : x.survives p b e sh)
    (null : p.1 = true → ∀ t, ¬ e.localEvent t) :
    (y).survives p b ⟨e.Part,e.localRead,e.assemble,e.issuerEvent,e.localEvent⟩ sh := by
  refine ⟨fun h t _ => null h t,?_⟩
  intro k hk z hz
  erw [eager x keys p b sh k] at hz
  exact orig.2 k (all k hk) z hz
end

end CredProofs.Security.Concrete.IssuerLaw
