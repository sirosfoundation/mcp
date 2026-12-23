import Audit.Sanity.Support
open CredProofs CredProofs.Paper CredProofs.Model CredProofs.Primitives
open OracleComp
noncomputable section
namespace Sanity
set_option maxHeartbeats 1300000

open Installation
def c : Commitment := ⟨Unit, Unit, Unit, Unit, pure (), pure (), fun _ _ _ => ()⟩
def F : Family c 1 1 :=
  ⟨Unit, 2, fun _ => ⟨1, Unit, Unit, fun _ _ _ => True, fun _ _ _ _ => True⟩⟩
def mem : F.Members := fun _ =>
  ⟨Unit, Bool, pure (), fun _ _ _ _ => pure (some false), fun _ _ _ _ _ => True⟩
def auth (ok : Prop) : Authentication c.Message Unit 1 :=
  ⟨Unit, Unit, Unit, fun _ _ => True, fun _ _ _ => ok, fun _ _ _ _ => True⟩
def side (ok : Prop) : Side F mem :=
  ⟨Unit, auth ok, fun _ _ => True, ⟨Unit,Bool,pure (),fun _ _ _ _ => pure (some false),fun _ _ _ _ _ => True⟩⟩
abbrev good := side True
abbrev s := good.installation
def req : F.Request := ⟨[],id,(),fun _ => id,fun _ => ()⟩
def x : Statement F Unit := ((),req)
def msg : Fin 1 → c.Message := fun _ => ()
def w : Witness F (auth True) := ⟨msg,(),fun _ => ()⟩
def inp : good.Input req := ⟨(),(),w⟩
def cv : CoreWitness c (auth True) 1 := ⟨msg,(),msg⟩
def fv : F.Witness := fun _ => ⟨msg,msg,()⟩
def pkt : s.Packet := (msg,some false,fun _ => some false)
def writer : s.Writer Unit := fun _ _ => (x,pkt)
def readers : s.Readers Unit := ⟨fun _ _ => pure (some cv),fun _ _ => pure (some fv)⟩
def all (g : Challenge) : g.Rules := ⟨fun _ _ _ => True, fun _ _ _ _ => True⟩
def classes (ok : Prop) : (side ok).installation.Classes id :=
  ⟨all _,all _,fun _ => True⟩
def start (ok : Prop) : Early (side ok).installation where
  State := Unit
  Nonce := Unit
  key := id
  encode := ⟨fun _ => (),fun _ => msg,
    fun _ => funext (fun _ => @Subsingleton.elim Unit _ _ _),fun _ => rfl⟩
  start := pure ((),())
  permitted _ _ := true
  sign _ _ := pure (some (),())
  fresh := pure ()
  nonceOK _ _ := True
theorem publicVectors : (start True).publicVectors := by
  refine ⟨fun _ _ _ => trivial,?_⟩
  exact fun _ _ _ _ => ⟨fun _ => funext (fun _ => @Subsingleton.elim Unit _ _ _),fun _ => trivial⟩
theorem visible : s.independentVisible := fun _ _ _ _ => law _
def wallet (ok : Prop) : (start ok).Wallet Unit 1 where
  beginAt _ := pure (.inr (msg,fun _ => pure ()))
  present _ _ _ _ := (req,pkt)
def hs (v : Bool) : s.core.Simulator := ⟨pure (),fun _ _ _ => pure (some v)⟩
def ps (v : Bool) (i : Fin F.count) : (mem i).Simulator :=
  ⟨pure (),fun _ _ _ => pure (some v)⟩
def fs (v : Bool) := F.byMember mem (ps v)
def sim (v : Bool) := s.dummy () (hs v) (fs false)
theorem wf : F.WellFormed req := by
  exact ⟨List.nodup_nil, Function.injective_id, by simp [req], fun _ => ⟨Function.injective_id,trivial⟩⟩
theorem ok : s.eligible () x w :=
  ⟨⟨trivial,wf,trivial⟩,trivial,by simp [x,req],fun _ => trivial⟩
theorem priv : s.corePrivate (hs false) 0 :=
  fun _ _ _ _ _ _ _ => le_of_eq (dd _)
theorem hid : c.PublicHiding := fun _ _ => law _
theorem noCollision : c.Binding (fun _ => True) 0 := by
  intro z _
  apply le_of_eq
  apply never
  rintro _ ⟨_,_,hne,_⟩
  exact hne rfl
theorem witnessFor {g : Challenge} (v : g.Witness) (hv : ∀ h z, g.valid h z v) :
    g.Knowledge (all g) 0 := by
  intros T t p _
  refine ⟨fun _ _ => pure (some v),trivial,le_of_eq ?_⟩
  apply (OracleComp.prEvent_eq_zero_iff _ _).2
  rintro ⟨a,y,r⟩ h ⟨_,hn⟩
  simp [Challenge.run] at h
  exact hn ⟨v, by grind, hv _ _⟩
theorem coreKnown : (s.coreTrial id).Knowledge (all _) 0 :=
  witnessFor cv fun _ _ => ⟨trivial,fun _ _ => rfl,fun _ => rfl⟩
theorem familyKnown : (F.game mem).Knowledge (all _) 0 :=
  witnessFor fv fun _ _ _ => ⟨trivial,fun _ => rfl⟩
theorem qual : s.qualified id (classes True) 0 0 0 :=
  ⟨coreKnown,familyKnown,noCollision⟩
end Sanity

namespace Sanity
open CredProofs.Model.Installation
def scale : s.LocalScale id :=
  ⟨fun _ => classes True,fun _ _ _ =>
    ⟨⟨fun _ _ _ a => a,fun _ _ _ _ a => a⟩,
      ⟨fun _ _ _ a => a,fun _ _ _ _ a => a⟩,fun _ a => a⟩⟩
def programs {h : Challenge} (r : h.Rules) : Programs h :=
  ⟨fun _ => r,fun _ _ _ => ⟨fun _ _ _ a => a,fun _ _ _ _ a => a⟩⟩
def access {X : Type} (r : X → Prop) : Access X :=
  ⟨fun _ => r,fun _ _ _ _ a => a⟩
end Sanity
