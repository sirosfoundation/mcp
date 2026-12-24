import CredProofs.Results.EntryCost
import CredProofs.Security.Concrete.PublicDate
import CredProofs.Security.Concrete.KeyedDate
import CredProofs.Security.Concrete.BbsRead
import CredProofs.Security.Concrete.PsRead

/-! App. D.C. DATE alone. Both public profiles pay two verifier reads. Keyed verification has three collection reads and three verifier reads. The cutoff is an observation of the original unlimited tape. -/
namespace CredProofs.Results.DateEntries
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
section
variable {H V : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup V] [Module Fr V]
open Registration

theorem ps (s : PsPort.Config G H V N D)
    (d : Slots.Client (Triad.Query (PsPort.Key H) N D G (PsPort.First V G)) (PsPort.Key H) S T N
      (PublicDate.Request (PsPort.Key H) N D G (PsPort.Body G)) q)
    (pre : Law (Phase (Triad.Query (PsPort.Key H) N D G (PsPort.First V G))
      Word (PsPort.Key H) S Vector6)) (u : Nat)
    (base : ReplayKit.prior (PublicDate.install _ (PsRead.credential s)) pre u) :
    EntryCost.guarantee (PublicDate.install _ (PsRead.credential s)) d pre u 2 :=
  EntryCost.publicCase _ _ _ false _ rfl base

theorem bbs (s : BbsPort.Config G H V N D)
    (d : Slots.Client (Triad.Query H N D G (BbsPort.First G)) H S T N
      (PublicDate.Request H N D G (BbsPort.Body G)) q)
    (pre : Law (Phase (Triad.Query H N D G (BbsPort.First G)) Word H S Vector6))
    (u : Nat) (base : ReplayKit.prior (PublicDate.install _ (BbsRead.credential s)) pre u) :
    EntryCost.guarantee (PublicDate.install _ (BbsRead.credential s)) d pre u 2 :=
  EntryCost.publicCase _ _ _ false _ rfl base
end

open SharpFrame SharpAudit
variable (s : Config G N D)
  (d : Slots.Client (Query G N D) G S T N (KeyedDate.Input G N D) q)
  (pre : Law (Phase (Query G N D) Word G S (Row G)))
  (u : Nat) (base : ReplayKit.prior (KeyedDate.install s) pre u)
local notation "f" => KeyedDate.install s
local notation "collected" => Collected.complete d (Slots.Protocol.key (KeyedDate.port s))

include base in
theorem keyed : EntryCost.guarantee (f) (collected) pre u 1 :=
  EntryCost.privateCase _ _ _ false _ rfl base

include base in
theorem capped (t : Nat) :
    let r := ReplayKit.issued (f) (collected) pre
    let e := ReplayKit.read (f) (collected) pre
    let sh := ReplayOrder.shuffle
    let ran := fun z : r.Trial => decide ((List.ofFn fun i => (z.2 i).2).sum ≤ t)
    let stopped := fun z : r.Trial =>
      (z.1, if ran z then some z.2 else none, 1 + min t (List.ofFn fun i => (z.2 i).2).sum)
    let law := stopped <$> r.trials sh
    let miss := probability (r.trials sh) fun z =>
      r.accepts z.1.1 z.1.2 ∧ ¬ (ran z ∧ r.recovered e z)
    sameLaw (Prod.fst <$> law) r.original ∧
    (∀ z, possible law z → z.2.2 ≤ t+1) ∧ r.unsupported ≤ miss ∧
    miss ≤ (u : Cost)/Fintype.card N +
      ((q+6 : Nat) : Cost)*((ell : Cost)/Fintype.card Word) +
      probability (r.trials sh) (fun z => ran z ∧ e.issuerEvent z) +
      probability (r.trials sh) (fun z => ran z ∧ e.localEvent z) +
      ((q+7 : Nat) : Cost) / ((t+1 : Nat) : Cost) := by
  intro r e sh
  have lay := ReplayKit.layout (f) (collected) pre u 1 le_rfl base
  exact @Recovery.capped _ _ _ r inferInstance enum u q ell t sh e rfl rfl lay
    (@AppliedReplay.faithful _ _ _ r inferInstance enum _ lay) ReplayOrder.law
    (ReplayKit.resolves (f) (collected) pre sh)
end

end CredProofs.Results.DateEntries
