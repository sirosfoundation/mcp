import CredProofs.Theory.Oracle.Journal

/-! Appendix on recovery. Trace the origins of the entitled rows in the
real service. The diary is an induction witness, not a new public output.
Its head is newest. The public log keeps its original chronological order. -/
namespace CredProofs.Theory.Oracle.Diary
open Model Model.Service Primitives OracleComp
variable {A W : Type} {o : Primitives.Oracle A W} (s : Service o)

inductive Entry where
  | signed (q : s.Request) (v : s.Credential)
  | reserve (i : Fin s.slots) (q : s.Request) (x : s.Secret) (v : s.Credential)
  | release (i : Fin s.slots) (q : s.Request) (x : s.Secret) (v : s.Credential)

def promotion : Entry s → Bool
  | .release _ _ _ _ => true
  | _ => false

abbrev Log := List (Entry s)
def rows : Log s → List s.Request
  | [] => []
  | .signed q _ :: t | .release _ q _ _ :: t => rows t ++ [q]
  | .reserve _ _ _ _ :: t => rows t

def released : Log s → List (Fin s.slots)
  | [] => []
  | .release i _ _ _ :: t => i :: released t
  | _ :: t => released t

def live (t : Log s) (i : Fin s.slots) : s.Slot → Prop
  | .unused => i ∉ released s t
  | .live q x a => ∃ v, a = some v ∧ Entry.reserve i q x v ∈ t ∧ i ∉ released s t
  | _ => True

variable (b : Limits)

/-- Every update records a supported transition of the original service.
Only a first corruption of the exact reserved credential appends a row.
Failures, reads, displays and cached releases preserve the row list. -/
inductive Trace : s.Journal → Log s → Prop where
  | start : Trace s.start []
  | keep {j t a r z} (prior : Trace j t)
      (step : possible (s.step b none j a) (r,z)) (same : z.entitled = j.entitled) :
      Trace z t
  | signed {j t q v z} (prior : Trace j t)
      (step : possible (s.step b none j (.direct q)) (.signed (some v),z))
      (issued : possible (s.issue q) (some v)) (added : z.entitled = j.entitled ++ [q]) :
      Trace z (.signed q v :: t)
  | reserve {j t i m q x v z} (prior : Trace j t)
      (step : possible (s.step b none j (.reserve i m)) (.enrolled q true,z))
      (free : j.cells i = .unused) (enrolled : possible (s.enroll m) (q,x))
      (issued : possible (s.issue q) (some v)) (stored : z.cells i = .live q x (some v))
      (same : z.entitled = j.entitled) : Trace z (.reserve i q x v :: t)
  | release {j t i q x v z} (prior : Trace j t)
      (step : possible (s.step b none j (.corrupt i)) (.released x v,z))
      (before : j.cells i = .live q x (some v)) (first : i ∉ released s t)
      (enrollment : Entry.reserve i q x v ∈ t)
      (added : z.entitled = j.entitled ++ [q]) : Trace z (.release i q x v :: t)

def valid (j : s.Journal) := ∃ t, Trace s b j t ∧ ∀ i, live s t i (j.cells i)

theorem exact_rows {j t} (p : Trace s b j t) :
    j.entitled = rows s t ∧ (released s t).Nodup := by
  induction p with
  | start => exact ⟨rfl,List.nodup_nil⟩
  | keep _ _ same ih => exact ⟨same.trans ih.1,ih.2⟩
  | signed _ _ _ add ih => exact ⟨by rw [add,rows,ih.1],ih.2⟩
  | reserve _ _ _ _ _ _ same ih => exact ⟨same.trans ih.1,ih.2⟩
  | release _ _ _ first _ add ih =>
    exact ⟨by rw [add,rows,ih.1], List.nodup_cons.mpr ⟨first,ih.2⟩⟩

theorem earlier {j t} (p : Trace s b j t) (i : Fin s.slots)
    (q : s.Request) (x : s.Secret) (v : s.Credential) (mem : Entry.release i q x v ∈ t) :
    ∃ later prior, t = later ++ Entry.release i q x v :: prior ∧
      Entry.reserve i q x v ∈ prior ∧ i ∉ released s prior := by
  induction p with
  | start => simp at mem
  | keep _ _ _ ih => exact ih mem
  | signed _ _ _ _ ih | reserve _ _ _ _ _ _ _ ih =>
    obtain ⟨l,r,h,m,f⟩ := ih (List.mem_cons.mp mem |>.resolve_left (fun h => Bool.noConfusion (show true = false from congrArg (promotion s) h)))
    exact ⟨_::l,r,by rw [h]; rfl,m,f⟩
  | release _ _ _ first enrollment _ ih =>
    rcases List.mem_cons.mp mem with h|h
    · cases h
      exact ⟨[],_,rfl,enrollment,first⟩
    · obtain ⟨l,r,hh,m,f⟩ := ih h
      exact ⟨_::l,r,by rw [hh]; rfl,m,f⟩

end CredProofs.Theory.Oracle.Diary
