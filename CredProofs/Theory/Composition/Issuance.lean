import CredProofs.Paper.Generic.Composition
import CredProofs.Paper.Generic.Members
import CredProofs.Paper.Generic.AppendixA
import CredProofs.Theory.Composition.Knowledge

/-! §IV.C. The actual issuer interaction is common to the run and its forwarding client. -/
namespace CredProofs.Theory.Composition.Issuance
open OracleComp ENNReal Model Model.Installation Primitives

open Early

variable {c : Commitment} {I : Type} {L N : Nat} {f : Family c L N}
  {a : Authentication c.Message I L} {s : Installation f a} (g : Early s)
  {T : Type} {cap : Nat} (w : g.Wallet T cap) (e : g.Extract T)

theorem explains_iff_exists_recovered : Paper.Lem.vectorExplains := by
  intro c I L N f a s g T cap w h t log rule
  constructor
  · rintro ⟨row,mem,r,ok,matchRow⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp mem
    exact ⟨r,ok,(rule.2 _ m _ _).mp matchRow ▸ hm⟩
  · rintro ⟨r,ok,mem⟩
    exact ⟨_,List.mem_map_of_mem mem,r,ok,(rule.2 _ r.1.messages _ _).mpr rfl⟩

theorem forward_preserves_log_and_output_law : Paper.Lem.forwardLaw := by
  intro c I L N f a s g T cap w e
  let issued := do
    let j ← a.generate
    let r ← interact (g.step j.1) cap (j.2,[]) (w.beginAt j.1)
    return (j.1,r.1,r.2.2)
  have sw := EvalDistEq.bind_bind_swap s.setup issued (fun h z => do
    let n ← g.fresh
    let r ← e h (z.1,z.2.1,n)
    return (z.1,z.2.2,r.map fun y => (y.1.messages,y.1.credential)))
  simp only [issued,bind_assoc,pure_bind] at sw
  simp only [sameLaw,run,earlyRun,forward,map_eq_bind_pure_comp,Function.comp_def,
    bind_assoc,pure_bind]
  exact sw

theorem public_law :
    (s.openedTrial g.key).run (g.marginal w) (g.writer w) e =
      (fun z => (z.1,g.writer w z.1 z.2.1,z.2.2.2)) <$> g.run w e := by
  let k : s.Parameters → g.Tape T → Law (Option (Evidence f a)) := e
  change (do
    let h ← s.setup
    let t ← g.marginal w
    return (h,g.writer w h t,← k h t)) =
      (fun z => (z.1,g.writer w z.1 z.2.1,z.2.2.2)) <$> (do
        let h ← s.setup
        let y ← g.earlyRun w
        return (h,y.1,y.2,← k h y.1))
  simp only [marginal,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]

theorem retained_law :
    (fun z => (z.1,z.2.1,z.2.2.1)) <$> g.run w e =ᵈ
      (do return (← s.setup, ← g.earlyRun w)) := by
  simp only [run,map_eq_bind_pure_comp,Function.comp_def,bind_assoc,pure_bind]
  refine EvalDistEq.bind_right s.setup fun h => EvalDistEq.bind_right _ fun t => ?_
  exact EvalDistEq.bind_const _ _

theorem unsupported_le_miss (pub : g.publicVectors) : g.unsupported w ≤ g.miss w e := by
  unfold Early.unsupported Early.miss probability
  erw [← (retained_law g w e).prEvent_eq,prEvent_map]
  refine prEvent_mono _ _ _ fun z miss => ⟨miss.1,?_⟩
  rintro ⟨r,_,ok⟩
  exact miss.2 ((explains_iff_exists_recovered g _ _ w z.1 z.2.1 z.2.2.1 pub).mpr ⟨r,ok⟩)

theorem miss_le_opening_error_add_forgery :
    g.miss w e ≤ (s.openedTrial g.key).miss (g.marginal w) (g.writer w) e +
      g.forge (g.forward w e) := by
  have law := forward_preserves_log_and_output_law g _ _ w e
  dsimp only [sameLaw] at law
  unfold Early.miss Challenge.miss Early.forge probability
  erw [public_law,prEvent_map,← law.prEvent_eq,prEvent_map]
  refine le_trans ?_ (prEvent_or_le _ _ _)
  refine prEvent_mono _ _ _ fun z miss => ?_
  by_cases good : succeeds
      (opens (g.key z.2.1.1) z.1.1 (g.writer w z.1 z.2.1).1 (g.writer w z.1 z.2.1).2.1)
      z.2.2.2
  · obtain ⟨r,found,ok⟩ := good
    exact Or.inr ⟨(r.1.messages,r.1.credential),
      congrArg (Option.map fun y => (y.1.messages,y.1.credential)) found,ok.1.1,
      fun mem => miss.2 ⟨r,found,ok,mem⟩⟩
  · exact Or.inl ⟨miss.1.2,good⟩

theorem issue_at (b : s.Classes g.key)
    (reader : g.Extract T → Prop) (client : Early.Forger (c := c) (a := a) T cap → Prop)
    (C F B : Cost) (pub : g.publicVectors) (q : s.qualified g.key b C F B)
    (cl : s.closes g.key b (g.marginal w) (g.writer w) (fun e =>
      reader (s.joint g.key e) ∧ client (g.forward w (s.joint g.key e)))) :
    ∃ e : g.Extract T, reader e ∧ client (g.forward w e) ∧
      g.unsupported w ≤ g.miss w e ∧
      g.miss w e ≤ C + F + B + g.forge (g.forward w e) := by
  obtain ⟨r,admitted,bound⟩ := Knowledge.exists_opening_reader_of_local_closure
    s g.key (g.marginal w) (g.writer w) _ _ _ _ _ q cl
  exact ⟨s.joint g.key r,admitted.1,admitted.2,unsupported_le_miss g w _ pub,
    (miss_le_opening_error_add_forgery g w _).trans (add_le_add bound le_rfl)⟩

theorem exists_reader_with_miss_le_local_add_forgery : Paper.Th.issue := by
  intro c I L N f a s g T cap w n clients reader client head rest bind pub q cl
  exact issue_at g w _ _ _ _ _ _ pub q cl

end CredProofs.Theory.Composition.Issuance
