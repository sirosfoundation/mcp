import CredProofs.Applied.DateDomain.Policy
import CredProofs.Applied.DateDomain.Deadline
import CredProofs.Theory.Append.Logged

/-! No authenticated-domain hypothesis. One forwarded signature client
at the original cap covers the projection. S11 then attaches the deadline
without changing which record must explain the submitted commitments. -/
namespace CredProofs.DateDomain
open OracleComp ENNReal Primitives Model Installation
noncomputable section
variable {r : ℕ} [Fact r.Prime] {G : Type} [AddCommGroup G] [Module (ZMod r) G]

namespace Provider
variable {s : Plan r G} (x : Provider s)
open Theory.Composition.Issuance
variable (g : Early x.old)

variable {T : Type} {cap : ℕ}

theorem issuance (w : g.Wallet T cap) (key : g.key = x.key)
    (policy : x.Policy g) (pub : g.publicVectors)
    (b : x.Classes) (permit : g.Extract T → Prop)
    (clients : Early.Forger (c:=s.c) (a:=x.auth) T cap → Prop)
    {C M B : Cost} (q : x.qualified b C M B)
    (closed : x.closed b (g.marginal w) (g.writer w)
      (fun e => permit e ∧ clients (g.forward w e))) :
    ∃ e, permit e ∧ clients (g.forward w e) ∧ g.unsupported w ≤ g.miss w e ∧
      g.miss w e ≤ C + M + B + g.forge (g.forward w e) := by
  obtain ⟨e,good,k⟩ := x.guardedAt b _ _ _ q closed
  exact ⟨e,good.1,good.2,unsupported_le_miss g w e pub,
    (x.loggedBound g w e key policy).trans (add_le_add k le_rfl)⟩

theorem loggedAddition (w : (s.d.issued g).Wallet T cap) (key : g.key = x.key)
    (policy : x.Policy g) (pub : g.publicVectors)
    (b : x.Classes) (oldPermit : g.Extract (s.d.system.Parameter × T) → Prop)
    (clients : Early.Forger (c:=s.c) (a:=x.auth) (s.d.system.Parameter × T) cap → Prop)
    (permit : (s.d.issued g).Extract T → Prop)
    (z : s.d.star.Rules) (binding : s.c.Client → Prop)
    {C M B D E J : Cost} (q : x.qualified b C M B)
    (old : let v := s.d.projectWallet g w
           x.closed b (g.marginal v) (g.writer v)
             (fun e => oldPermit e ∧ clients (g.forward v e)))
    (extra : ∀ l, oldPermit l → s.d.issueClosed g w l z binding permit)
    (fresh : s.deadlineInputs z D E) (bind : s.c.Binding binding J) :
    let v := s.d.projectWallet g w
    let j := s.d.issued g
    ∃ e R, oldPermit e ∧ clients (g.forward v e) ∧ permit R ∧
      g.unsupported v ≤ g.miss v e ∧
      g.miss v e ≤ C + M + B + g.forge (g.forward v e) ∧
      j.unsupported w ≤ j.miss w R ∧
      j.miss w R ≤ g.miss v e + (D+E) + J ∧
      j.miss w R ≤ C + M + B + g.forge (g.forward v e) + (D+E) + J := by
  obtain ⟨e,ok,admitted,original,earlier⟩ :=
    x.issuance g (s.d.projectWallet g w) key policy pub b oldPermit clients q old
  obtain ⟨R,keep,unsupported,bound⟩ :=
    Theory.Append.Logged.appendIssuedRecovery s.d g T cap w oldPermit permit e z binding
      (D+E) J pub ok extra (s.deadline fresh) bind
  exact ⟨e,R,ok,admitted,keep,original,earlier,unsupported,bound,
    bound.trans (add_le_add (add_le_add earlier le_rfl) le_rfl)⟩

end Provider
end
end CredProofs.DateDomain
