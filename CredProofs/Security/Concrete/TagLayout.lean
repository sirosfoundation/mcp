import CredProofs.Security.Concrete.WideWords
import CredProofs.Security.Concrete.SharpSlots

/-! §VII. Projection of any query to its unique nonce and slot gives the advertised covers before any word is sampled. -/
namespace CredProofs.Security.Concrete.TagLayout
open OracleComp ENNReal Schemes Primitives

open Model Schemes.Honest Concrete.Scalars
noncomputable section
variable {A I R S T N P E : Type} {q m : Nat} {o : Oracle A Word}
open Concrete.Slots
variable (f : Slots.Protocol A I R N P E m)
  (d : Slots.Client A I S T N P q) (pre : Law (Phase A Word I S R)) (nonce : Law N)
  (o : Oracle A Word)
local notation "g" => (game f d pre nonce o)

open Concrete.WideWords

theorem layout [Fintype N] [Nonempty N] (count charged : Nat)
    (pos : 1 ≤ charged) (unif : Schemes.uniform nonce) (words : o.fresh = word)
    (base : ∀ z, possible pre z → Replay.cover count (fun a => (z.table a).isSome) ∧
      ∀ l ∈ z.entitled, f.issued z.issuer l)
    (owner : A → N) (index : A → Fin m)
    (aligned : ∀ p i, owner (f.key p i) = f.session p ∧ index (f.key p i) = i) :
    @Replay.layout _ _ _ g inferInstance (inferInstanceAs (Fintype N)) ⟨count,charged,1,ell⟩ := by
  refine ⟨⟨Fintype.card_pos,words.symm ▸ uniform_word⟩,(show 0 < Fintype.card N from Fintype.card_pos),unif,base,
    ?_,?_,fun _ w => wordCover w,fun _ _ h => h rfl,?_⟩
  · intro a
    refine singleton pos _ a owner ?_
    rintro n ⟨p,i,rfl,hn⟩
    exact hn.symm.trans (aligned p i).1.symm
  · intro a
    refine singleton le_rfl _ a index ?_
    rintro i ⟨p,rfl⟩
    exact (aligned p i).2.symm
  · intro p p' i same
    exact congrArg Sum.inl same

open Concrete.NativePair Concrete.SharpFrame Concrete.SharpAudit
variable {G D : Type} [AddCommGroup G] [Module Fr G] (s : Config G N D)

def owner : Query G N D → N
  | .holder f _ _ | .validity f _ _ => f.nonce
  | .date t => t.2.2.1
  | .pm t => t.2.2.1

def index : Query G N D → Fin 4
  | .holder .. => 0
  | .validity .. => 1
  | .date .. => 2
  | .pm .. => 3

theorem tags (p : Packet G N D) (i : Fin 4) :
    owner (address s p i) = p.header.nonce ∧ index (address s p i) = i := by
  fin_cases i <;> exact ⟨rfl,rfl⟩

theorem keyed [Fintype N] [Nonempty N]
    (client : Slots.Client (Query G N D) G S T N (Packet G N D) q)
    (beginAt : Law (Phase (Query G N D) Word G S (Row G))) (count : Nat)
    (base : ∀ z, possible beginAt z → Replay.cover count (fun a => (z.table a).isSome) ∧
      ∀ l ∈ z.entitled, (SharpSlots.protocol s).issued z.issuer l) :
    @Replay.layout _ _ _ (game (SharpSlots.protocol s) client beginAt (draw N) (oracle G N D))
      inferInstance (inferInstanceAs (Fintype N))
      ⟨count,1,1,ell⟩ :=
  layout (SharpSlots.protocol s) client beginAt (draw N) (oracle G N D) count 1 le_rfl (atoms N) rfl base owner index (tags s)

end

end CredProofs.Security.Concrete.TagLayout
