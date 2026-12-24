import CredProofs.Theory.Oracle.DiaryChanges

/-! Proposition after shows, provenance of the one-credential slots.
The same proof uses a full request (including the holder point when present)
and the actual returned signature, with no inference about the presenter's identity. -/
namespace CredProofs.Theory.Oracle.Diary
open Model Model.Service Primitives OracleComp
variable {A W X : Type} {o : Primitives.Oracle A W}
    (s : Service o) (b : Limits) {j : s.Journal} {t : Log s}

theorem read (tr : Trace s b j t) (slots : ∀ i, live s t i (j.cells i))
    (a : A) : preserves s b j (.read a) := by
  intro z step
  have hz := step
  simp only [possible,Service.step] at hz
  split at hz
  · have eq := eq_of_mem_support_pure _ hz
    subst z
    exact ⟨⟨t,.keep tr step rfl,slots⟩,trivial⟩
  erw [mem_support_bind_iff] at hz
  obtain ⟨⟨w,u⟩,_,hz⟩ := hz
  have eq := eq_of_mem_support_pure _ hz
  subst z
  exact ⟨⟨t,.keep tr step rfl,slots⟩,trivial⟩

theorem display (tr : Trace s b j t) (slots : ∀ i, live s t i (j.cells i))
    (i : Fin s.slots) (n : s.Nonce) : preserves s b j (.display i n) := by
  intro z step
  have hz := step
  simp only [possible,Service.step] at hz
  split at hz
  · have eq := eq_of_mem_support_pure _ hz
    subst z
    exact ⟨⟨t,.keep tr step rfl,slots⟩,trivial⟩
  split at hz
  · rename_i q x a hc
    have old := slots i
    rw [hc,live] at old
    obtain ⟨v,rfl,_⟩ := old
    erw [mem_support_bind_iff] at hz
    obtain ⟨⟨y,u⟩,_,hz⟩ := hz
    have eq := eq_of_mem_support_pure _ hz
    subst z
    exact ⟨⟨t,.keep tr step rfl,slots⟩,trivial⟩
  · have eq := eq_of_mem_support_pure _ hz
    subst z
    exact ⟨⟨t,.keep tr step rfl,slots⟩,trivial⟩

theorem each (hj : valid s b j) (a : s.Action) : preserves s b j a := by
  obtain ⟨t,tr,slots⟩ := hj
  rcases a with q|⟨i,m⟩|⟨i,n⟩|a|i
  · exact direct s b tr slots q
  · exact reserve s b tr slots i m
  · exact display s b tr slots i n
  · exact read s b tr slots a
  · exact release s b tr slots i

theorem only_on_corruption (hj : valid s b j) (a : s.Action)
    (x : s.Secret) (v : s.Credential) (z : s.Journal)
    (h : possible (s.step b none j a) (.released x v,z)) :
    ∃ i, a = .corrupt i :=
  (each s b hj a _ h).2

theorem reachable (n : Nat) (p : s.Strategy X n) (z : Option X × s.Journal)
    (hz : possible (s.execute b none n s.start p) z) : valid s b z.2 :=
  Journal.finish s b none (valid s b) (fun _ hj _ a y hy => (each s b hj a y hy).1)
    n p s.start ⟨[],.start,fun _ => List.not_mem_nil⟩ rfl z hz

/-- Every entitlement row has an actual signature event, with exact
request and signature retained on the corruption branch. -/
theorem backed {u : s.Journal} {log : Log s} (p : Trace s b u log)
    {q : s.Request} (h : q ∈ u.entitled) :
    ∃ v, possible (s.issue q) (some v) ∧
      (Entry.signed q v ∈ log ∨ ∃ i x, Entry.release i q x v ∈ log) := by
  let enrollment : Entry s → Bool
    | .reserve _ _ _ _ => true
    | _ => false
  have drawn {z : s.Journal} {l : Log s} (tr : Trace s b z l)
      (i : Fin s.slots) (x : s.Secret) (v : s.Credential)
      (m : Entry.reserve i q x v ∈ l) : possible (s.issue q) (some v) := by
    induction tr with
    | start => simp at m
    | keep _ _ _ ih => exact ih m
    | signed _ _ _ _ ih | release _ _ _ _ _ _ ih =>
      rcases List.mem_cons.mp m with bad|ok
      · exact Bool.noConfusion (show true = false from congrArg enrollment bad)
      · exact ih ok
    | reserve _ _ _ _ issue _ _ ih =>
      rcases List.mem_cons.mp m with he|ok
      · cases he
        exact issue
      · exact ih ok
  have later {v : s.Credential} {t : Log s} (a : Entry s)
      (prev : Entry.signed q v ∈ t ∨ ∃ i x, Entry.release i q x v ∈ t) :
      Entry.signed q v ∈ a :: t ∨ ∃ i x, Entry.release i q x v ∈ a :: t := by
    rcases prev with mem|⟨i,x,mem⟩
    · exact .inl (List.mem_cons_of_mem _ mem)
    · exact .inr ⟨i,x,List.mem_cons_of_mem _ mem⟩
  induction p with
  | start => simp [Service.start] at h
  | keep _ _ eq ih => exact ih (eq ▸ h)
  | reserve _ _ _ _ _ _ eq ih =>
    obtain ⟨v,hv,m⟩ := ih (eq ▸ h)
    exact ⟨v,hv,later _ m⟩
  | signed _ _ iss he ih =>
    rw [he,List.mem_append,List.mem_singleton] at h
    rcases h with m|rfl
    · obtain ⟨v,hv,mm⟩ := ih m
      exact ⟨v,hv,later _ mm⟩
    · exact ⟨_,iss,.inl List.mem_cons_self⟩
  | release prior _ _ _ en he ih =>
    rw [he,List.mem_append,List.mem_singleton] at h
    rcases h with m|rfl
    · obtain ⟨v,hv,mm⟩ := ih m
      exact ⟨v,hv,later _ mm⟩
    · exact ⟨_,drawn prior _ _ _ en,.inr ⟨_,_,List.mem_cons_self⟩⟩

theorem provenance (n : Nat) (p : s.Strategy X n) (z : Option X × s.Journal)
    (hz : possible (s.execute b none n s.start p) z) :
    ∃ trail, Trace s b z.2 trail ∧ z.2.entitled = rows s trail ∧
      (released s trail).Nodup ∧
      (∀ q ∈ z.2.entitled, ∃ v, possible (s.issue q) (some v) ∧
        (Entry.signed q v ∈ trail ∨ ∃ i x, Entry.release i q x v ∈ trail)) ∧
      ∀ i q x v, Entry.release i q x v ∈ trail →
        ∃ later prior, trail = later ++ Entry.release i q x v :: prior ∧
          Entry.reserve i q x v ∈ prior ∧ i ∉ released s prior := by
  obtain ⟨t,tr,_⟩ := reachable s b n p z hz
  exact ⟨t,tr,(exact_rows s b tr).1,(exact_rows s b tr).2,fun _ => backed s b tr,earlier s b tr⟩

end CredProofs.Theory.Oracle.Diary
