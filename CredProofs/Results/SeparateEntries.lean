import CredProofs.Results.EntryCost
import CredProofs.Security.Concrete.SeparatePublic
import CredProofs.Security.Concrete.SeparateKeyed

/-! App. D.C–D. Disjoint profiles at arbitrary public three-commitment digests with computed reader outputs and the actual post-nonce collector for the keyed row. -/
namespace CredProofs.Results.SeparateEntries
open OracleComp ENNReal Schemes Primitives

open Model Security.Concrete Security.Concrete.Scalars Security.Concrete.WideWords
open Schemes.Honest
noncomputable section
variable {G N D S T : Type} [AddCommGroup G] [Module Fr G]
  [enum : Fintype N] [Nonempty N] {q : Nat}
section
variable {H V : Type} [AddCommGroup H] [Module Fr H] [AddCommGroup V] [Module Fr V]
open Registration
open SeparatePublic SeparatePort

theorem ps (s : PsPort.Config G H V N D) (hash : Hash (PsPort.Key H) N G D)
    (d : Slots.Client (Query (PsPort.Key H) N D G (PsImage V G)) (PsPort.Key H) S T N
      (Input (PsPort.Key H) N D G (PsBody G)) q)
    (pre : Law (Phase (Query (PsPort.Key H) N D G (PsImage V G)) Word (PsPort.Key H) S Vector6))
    (u : Nat) (base : ReplayKit.prior (install _ (psCheck s hash)) pre u) :
    EntryCost.guarantee (install _ (psCheck s hash)) d pre u 3 :=
  EntryCost.publicCase _ _ _ true _ rfl base

theorem bbs (s : BbsPort.Config G H V N D) (hash : Hash H N G D)
    (d : Slots.Client (Query H N D G (BbsImage G)) H S T N (Input H N D G (BbsBody G)) q)
    (pre : Law (Phase (Query H N D G (BbsImage G)) Word H S Vector6))
    (u : Nat) (base : ReplayKit.prior (install _ (bbsCheck s hash)) pre u) :
    EntryCost.guarantee (install _ (bbsCheck s hash)) d pre u 3 :=
  EntryCost.publicCase _ _ _ true _ rfl base
end

open SeparateKeyed
theorem keyed (s : SharpFrame.Config G N D) (hash : SeparatePort.Hash G N G D)
    (d : Slots.Client (Query G N D) G S T N (Input G N D) q)
    (pre : Law (Phase (Query G N D) Word G S (Row G)))
    (u : Nat) (base : ReplayKit.prior (install s hash) pre u) :
    EntryCost.guarantee (install s hash)
      (Collected.complete d (port s hash).key) pre u 1 :=
  EntryCost.privateCase _ _ _ true _ rfl base

end

end CredProofs.Results.SeparateEntries
