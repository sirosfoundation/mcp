import CredProofs.Security.Concrete.Delivery

/-! App. D.E. The public report is sent before the issuer applies the final decision. Preserve the complete charge and signing history. -/
namespace CredProofs.Security.Concrete.Voucher
open OracleComp ENNReal Schemes Primitives

open Model Model.Replay Concrete.Delivery
open scoped Classical
noncomputable section
variable {A W : Type} {o : Oracle A W} {r : Replay A W o}
  (x : Installation r) (p : Profile) (b : Counts) (sh : W → Law (List W))

abbrev Ticket := Receipt x.Key r.Row x.Out
abbrev Record := Ticket x × Option (r.Nonce × r.Run)

def published : Law (Record x) := do
  let k ← x.keys
  let some (old,a) ← x.registration.auxiliary k | return (⟨k,p.extraCall,0,[],none⟩,none)
  let ((v,j),paid) ← x.run p b k (some a)
  let rows := old.toList ++ j.successes.map x.row
  let receipt := Receipt.mk k (p.extraCall + j.calls) paid rows
  if v.isNone then return (receipt none,none)
  let (n,y,out) ← send x sh (x.publish k) (v.getD x.halted) j.table
  return (receipt out,some (n,y))

def bill (w : Record x) : Ticket x :=
  match w.2 with
  | none => w.1
  | some (n,y) => {w.1 with output := scored x (x.publish w.1.key) (n,y,w.1.output)}

theorem exact_law (blank : emptyCase x) (program : x.reporter p b sh) :
    x.provider =ᵈ bill x <$> published x p b sh := by
  change x.provider = x.switched p b sh at program
  rw [program]
  simp only [Installation.switched,published,map_bind]
  refine EvalDistEq.bind_right _ fun k => ?_
  refine EvalDistEq.bind_right _ ?_
  rintro (_|⟨old,a⟩)
  · rw [map_pure]
    exact EvalDistEq.rfl
  · dsimp only
    rw [map_bind]
    refine EvalDistEq.bind_right _ ?_
    rintro ⟨⟨v,j⟩,checks⟩
    dsimp only
    cases v with
    | none =>
      simp only [Option.isNone_none,↓reduceIte,map_pure]
      exact EvalDistEq.rfl
    | some v =>
      simp only [Option.isNone_some,Bool.false_eq_true,↓reduceIte,map_bind,map_pure]
      exact law x sh (x.phase k (some v) j.table j.entitled)
        (Receipt.mk k (p.extraCall + j.calls) checks (old.toList ++ j.successes.map x.row)) blank

theorem monotone (w : Record x) (f : x.Key → List r.Row → x.Out → Prop) :
    succeeds (f (bill x w).key (bill x w).log) (bill x w).output →
    succeeds (f w.1.key w.1.log) w.1.output := by
  rcases w with ⟨z,_|⟨n,y⟩⟩
  · exact id
  · change succeeds (f z.key z.log) (scored x (x.publish z.key) (n,y,z.output)) → _
    unfold scored
    split
    · exact id
    · rintro ⟨u,h,_⟩
      cases h

theorem bounded (blank : emptyCase x) (program : x.reporter p b sh) (bd : x.bounded p b)
    (w : Record x) (hw : possible (published x p b sh) w) :
    w.1.calls ≤ p.signing b ∧ w.1.checks ≤ p.checks b := by
  have he := exact_law x p b sh blank program
  have hh : bill x w ∈ support x.provider := by
    have hpos : 0 < probability x.provider (· = bill x w) := by
      rw [probability,he _,prEvent_map]
      exact (prEvent_pos_iff _ _).mpr ⟨w,hw,rfl⟩
    obtain ⟨z,hz,rfl⟩ := (prEvent_pos_iff _ _).mp hpos
    exact hz
  have cap := bd _ hh
  rcases w with ⟨z,_|⟨n,y⟩⟩ <;> exact cap

def fees : Law (Ticket x) := Prod.fst <$> published x p b sh

theorem upper (blank : emptyCase x) (program : x.reporter p b sh)
    (f : x.Key → List r.Row → x.Out → Prop) :
    let ev := fun w : Ticket x => succeeds (f w.key w.log) w.output
    probability x.provider ev ≤ probability (fees x p b sh) ev := by
  intro ev
  rw [probability,(exact_law x p b sh blank program) ev,prEvent_map,fees,probability,prEvent_map]
  exact prEvent_mono _ _ _ (fun w => monotone x w f)

theorem fees_bound (blank : emptyCase x) (program : x.reporter p b sh) (bd : x.bounded p b)
    (w : Ticket x) (hw : possible (fees x p b sh) w) :
    w.calls ≤ p.signing b ∧ w.checks ≤ p.checks b := by
  rw [possible,fees,support_map] at hw
  obtain ⟨z,hz,rfl⟩ := hw
  exact bounded x p b sh blank program bd z hz
end

end CredProofs.Security.Concrete.Voucher
