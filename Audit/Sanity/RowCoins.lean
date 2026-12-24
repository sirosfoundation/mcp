import Audit.Sanity.Rows
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives CredProofs.Schemes
open OracleComp
noncomputable section
namespace Sanity.Rows
set_option maxHeartbeats 1800000

/- A check on the three-outcome BBS law and the two-outcome keyed law.
   Couple the constant conditional credential to the real exponent draw. -/
theorem constantCost {n : Nat} {T : Type} (a : T) (g : Fin (n+1) → T)
    (price : Fin (n+1) → Cost)
    (h : ∀ i, g i = a ∨ price i = 1) :
    distance (pure a) (g <$> ProbComp.uniformFin n) ≤
      (∑ i, price i) / (n+1 : Nat) := by
  let : MeasurableSpace T := ⊤
  have cmp := measureETVDist_bind_bind_le_lintegral (ProbComp.uniformFin n)
    (fun _ => pure a) (fun i => pure (g i))
    (measurable_of_finite _) (measurable_of_finite _) price
    (Filter.Eventually.of_forall (fun i => by
      rcases h i with eq|eq
      · rw [eq,measureETVDist_self]; exact zero_le
      · rw [eq]; exact measureETVDist_le_one _ _))
  rw [ProbComp.lintegral_evalDist_uniformFin] at cmp
  unfold measureETVDist at cmp
  rw [OracleComp.evalDist_bind_const] at cmp
  rw [Nat.cast_add,Nat.cast_one]
  exact cmp

namespace Public
open Draw (K fieldDraw m)
def Y : Fin 6 → K := fun i => if i = 0 then 1 else 0
def num : (Fin 6 → K) → K := Relations.messageBase 1 0 Y 0
theorem nonzero (u : K) : num (m u) = 1 := by
  simp [num,Relations.messageBase,Y,m]
def reg : Provider Kˣ K K Unit (K × K) (K × K) :=
  .bbs id fieldDraw 1 (fun a b : K => a*b) 1 0 Y (fun _ => 0) id m (fun w => w 3)
    (fun _ => .inl (0,0,0))

/- Change request 7. A previous row suppresses a duplicate authentication only.
   These two alternatives do not require a credential, even on a nonempty log. -/
example (log : List K) :
    (Provider.bbs (Row := K) (Out := Unit) id fieldDraw 1 (fun a b : K => a*b)
      1 0 Y (fun _ => 0) id m (fun w => w 3)
      (fun _ => .inr (.inl (-1)))).tests 1 log () 0 := by
  change (1:K) + -1 = 0
  exact add_neg_cancel _

example (q : K) :
    (Provider.bbs (Row := K) (Out := Unit) id fieldDraw 1 (fun a b : K => a*b)
      0 0 (fun _ => 0) (fun _ => 0) id m (fun w => w 3)
      (fun _ => .inr (.inr q))).tests 1 [q] () 0 := by
  change Relations.messageBase (0 : K) 0 (fun _ => 0) 0 (m q) = 0
  simp [Relations.messageBase]

example : ¬ reg.tests 1 [0] () 0 := by
  intro h
  exact h.2 (List.mem_map.mpr ⟨0,List.mem_singleton_self _,rfl⟩)

def sample := BBS.supply fieldDraw num 1
theorem sampleLaw : sample.vector = Draw.aux.vector := by
  change BBS.selected num <$> fieldDraw = m <$> fieldDraw
  have he : BBS.selected num = m := by
    funext u
    unfold BBS.selected
    have nz : num ![0,1,1,u,0,0] ≠ 0 := by rw [show num ![0,1,1,u,0,0] = 1 from nonzero u]; decide
    simp [nz,m]
  rw [he]

theorem eligible : sample.eligible 3 := by
  refine ⟨?_,?_,?_⟩
  · intro w hw
    rw [sampleLaw] at hw
    obtain ⟨⟨a,b⟩,_⟩ := Draw.ok.1 w hw
    have eq := hw
    change w ∈ support (m <$> fieldDraw) at eq
    rw [support_map] at eq
    obtain ⟨u,_,rfl⟩ := eq
    exact ⟨⟨a ▸ one_ne_zero,b ▸ one_ne_zero⟩,by change num (m u) ≠ 0; rw [nonzero]; decide⟩
  · intro w hw
    rw [sampleLaw] at hw
    change w ∈ support (m <$> fieldDraw) at hw
    rw [support_map] at hw
    obtain ⟨u,_,rfl⟩ := hw
    have eq : sample.sign (m u) = Draw.aux.sign (m u) := by
      change BBS.draw fieldDraw num 1 (m u) = BBS.draw fieldDraw (fun _ => (1:K)) 1 (m u)
      simp [BBS.draw,BBS.response,nonzero]
    rw [eq,Draw.two]
    norm_num
  · intro w
    rw [sampleLaw]
    exact Draw.ok.2.2 w

theorem provision : reg.supplied 1 3 (fun x => x = x ∧ true = true) := by
  refine ⟨eligible,?_,?_⟩
  · intro w hw
    change possible sample.vector w at hw
    rw [sampleLaw] at hw
    change w ∈ support (m <$> fieldDraw) at hw
    rw [support_map] at hw
    obtain ⟨u,_,rfl⟩ := hw
    exact ⟨rfl,rfl,rfl⟩
  · intro _
    change probability sample.vector (fun w => some (m 0) = some w) ≤ _
    have eq : (fun w => some (m 0) = some w) = (fun w => w = m 0) :=
      by funext w; simp [eq_comm]
    rw [eq]
    exact eligible.2.2 _

def sig : K × K := ((1 + 1 : K)⁻¹ • (1 : K),1)
def answer (u : Fin 3) : Option (K × K) := if u = 1 then some sig else none
theorem signed (q : K) : reg.sign 1 q = answer <$> ProbComp.uniformFin 2 := by
  change BBS.draw fieldDraw num 1 (m q) = answer <$> fieldDraw
  unfold BBS.draw
  apply congrArg (fun f : K → Option (K × K) => f <$> fieldDraw)
  funext u
  unfold BBS.response
  rw [nonzero]
  change Fin 3 at u
  fin_cases u <;> rfl

theorem split (q : K) : ∃ d : Law (K × K),
    sameLaw (reg.sign 1 q) (do
      if ← reg.ready then return some (← d) else return none) ∧
    distance (some <$> d) (reg.sign 1 q) ≤ Profile.bbs.lazyRate 3 := by
  rw [signed]
  refine ⟨pure sig,?_,?_⟩
  · let step := fun u : Fin 3 =>
      if decide ((u : K) ≠ 0 ∧ (u : K) ≠ -1) then some sig else none
    have eq : answer = step := by funext u; fin_cases u <;> rfl
    rw [eq]
    simp only [reg,Provider.ready,bind_map_left,pure_bind]
    have f : (fun a : K => if decide (a ≠ 0 ∧ a ≠ -1) then
        (pure (some sig) : Law _) else pure none) = (fun a => pure (step a)) := by
      funext a
      unfold step
      change Fin 3 at a
      fin_cases a <;> rfl
    rw [f]
    exact law _
  · let price : Fin 3 → Cost := fun i => if i = 1 then 0 else 1
    have h : ∀ i, answer i = some sig ∨ price i = 1 := by
      intro i; fin_cases i <;> simp [answer,price]
    have cmp := constantCost (n := 2) (some sig) answer price h
    change distance (pure (some sig)) _ ≤ 2 / (↑(3:Nat) : Cost)
    rw [Fin.sum_univ_three] at cmp
    norm_num [price] at cmp ⊢
    exact cmp

end Public

theorem atTwo {T : Type} (f : Fin 2 → Law T) (test : T → Prop) :
    probability (ProbComp.uniformFin 1 >>= f) test =
      (probability (f 0) test + probability (f 1) test)/2 := by
  unfold probability
  rw [map_bind,prEvent_bind _ _ (measurable_of_finite _),
    ProbComp.lintegral_evalDist_uniformFin,Fin.sum_univ_two]
  norm_num

namespace Registered
abbrev F := ZMod 2
abbrev G := F × F
def U : G := (1,0)
def H : G := (0,1)
def field : Law F := ProbComp.uniformFin 1
theorem atoms : uniform field := by
  intro i
  let j : Fin 2 := i
  change probability (ProbComp.uniformFin 1) (· = j) = (↑(2:Nat) : Cost)⁻¹
  unfold probability
  rw [ProbComp.prEvent_uniformFin]
  simp [Finset.filter_eq']
  norm_num

def zeroVec : Fin 6 → F := fun _ => 0
def reg : Provider Fˣ G Unit Unit (G × F) Unit :=
  .sharp id field U H 0 (fun _ => 0) U H id (fun _ => (H,zeroVec))
    (fun _ => ⟨none,[],none⟩)

def sig : G × F := ((1 + 0 : F)⁻¹ • H,0)
def answer (u : Fin 2) : Option (G × F) := if u = 0 then some sig else none
theorem signed (q : Unit) : reg.sign 1 q = answer <$> ProbComp.uniformFin 1 := by
  change Keyed.issue field (0:G) (fun _ => 0) 1 H zeroVec = answer <$> field
  have hn : Keyed.numerator (0:G) (fun _ => 0) H zeroVec = H := by simp [Keyed.numerator]
  unfold Keyed.issue
  rw [hn]
  change (field >>= _) = field >>= (fun i => pure (answer i))
  apply congrArg (fun f : F → Law (Option (G × F)) => field >>= f)
  funext i
  change Fin 2 at i
  fin_cases i <;> rfl

theorem split (q : Unit) : ∃ d : Law (G × F),
    sameLaw (reg.sign 1 q) (do
      if ← reg.ready then return some (← d) else return none) ∧
    distance (some <$> d) (reg.sign 1 q) ≤ (1 : Cost) / (↑(2:Nat) : Cost) := by
  rw [signed]
  refine ⟨pure sig,?_,?_⟩
  · intro test
    simp only [reg,Provider.ready,Keyed.readyCoin,bind_map_left,pure_bind]
    let response := fun i : Fin 2 => if decide ((i : F) ≠ 0) then
      (pure (some sig) : Law _) else pure none
    change probability (ProbComp.uniformFin 1 >>= (fun i => pure (answer i))) test =
      probability (ProbComp.uniformFin 1 >>= response) test
    rw [atTwo,atTwo,add_comm]
    rfl
  · let price : Fin 2 → Cost := fun i => if i = 0 then 0 else 1
    have h : ∀ i, answer i = some sig ∨ price i = 1 := by
      intro i; fin_cases i <;> simp [answer,price]
    have cmp := constantCost (n := 1) (some sig) answer price h
    rw [Fin.sum_univ_two] at cmp
    norm_num [price] at cmp ⊢
    exact cmp
end Registered
end Sanity.Rows
