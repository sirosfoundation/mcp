import CredProofs.Security.Issuer.Stage

/-! §VII.B–C. Preserve the actual number of charged signing and keyed verification requests, including on early stops. -/
namespace CredProofs.Security.Issuer.Budget
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Lemmas.Probability.Expectation Lemmas.Probability.Distance
open Lemmas.Probability.Bind Lemmas.Probability.Events
noncomputable section
variable {A W : Type} {o : Oracle A W} {game : Replay A W o}
  (x : Installation game) (p : Profile) (b : Counts) (r : Nat) (k : x.Key)

open Stage
variable (sh : W → Law (List W))

def ticket (a : Option (Option game.Row × x.Aux)) : Law (Ticket x) := do
  let some (old,y) := a | return ⟨k,p.extraCall,0,[],none⟩
  let ((v,j),paid) ← x.run p b k (some y)
  let rows := old.toList ++ j.successes.map x.row
  let make := Receipt.mk k (p.extraCall + j.calls) paid rows
  if v.isNone then return make none
  let h := x.phase k v j.table j.entitled
  let z ← ({game with first := pure h} : Replay A W o).trials sh
  return make (x.report (x.publish k) z.1.1.2.1 z.1.2 z.2)

theorem identity :
    x.switched p b sh =
      x.keys >>= fun key => x.registration.auxiliary key >>= ticket x p b key sh := rfl

theorem limits (report : x.reporter p b sh)
    (all : ∀ k, possible x.keys k → stage x p b r k) :
    x.bounded p b := by
  intro z hz
  change x.provider = x.switched p b sh at report
  rw [report,identity,possible,mem_support_bind_iff] at hz
  obtain ⟨k,hk,hz⟩ := hz
  rw [mem_support_bind_iff] at hz
  obtain ⟨(_|⟨old,y⟩),ha,hz⟩ := hz
  · have eq := eq_of_mem_support_pure _ hz
    subst z
    refine ⟨?_,Nat.zero_le _⟩
    change p.extraCall ≤ p.signing b
    rcases p with ⟨_|_,_|_⟩ <;> simp [Profile.extraCall,Profile.signing]
  · erw [mem_support_bind_iff] at hz
    obtain ⟨⟨⟨v,j⟩,paid⟩,hy,hz⟩ := hz
    obtain ⟨calls,checks,_⟩ := ((all k hk).2 old y ha).1 _ hy
    cases v with
    | none =>
      have eq := eq_of_mem_support_pure _ hz
      subst z
      exact ⟨calls,checks⟩
    | some v =>
      erw [mem_support_bind_iff] at hz
      obtain ⟨_,_,hz⟩ := hz
      rw [eq_of_mem_support_pure _ hz]
      exact ⟨calls,checks⟩

end

end CredProofs.Security.Issuer.Budget
