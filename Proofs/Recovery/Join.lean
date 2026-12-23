import Spec.Presentation.Recovery

namespace Proofs
open OracleComp OracleSpec ENNReal Spec

variable {L R J : Game} {B : Binding} (i : Installation L R J B)

theorem recoverAt (sound : i.cmp.Sound) (aligned : i.Aligned)
    {T} (p : J.Client T) (α η β : ℝ≥0∞) : i.RecoverAt p α η β := by
  intro closed core family binding
  obtain ⟨l,hl,hα⟩ := core _ _ closed.1
  obtain ⟨r,hr,hη⟩ := family _ _ closed.2.1
  have hβ := binding _ (closed.2.2.1 l r hl hr)
  refine ⟨i.read T p l r, closed.2.2.2 l r hl hr, ?_⟩
  obtain ⟨ll,rr,bb,jj⟩ := aligned T p l r
  rw [ll] at hα
  rw [rr] at hη
  rw [bb] at hβ
  rw [jj]
  refine le_trans ?_ (add_le_add hα (add_le_add hη hβ))
  refine le_trans ?_ ((prEvent_or_le _ _ _).trans (add_le_add le_rfl (prEvent_or_le _ _ _)))
  exact prEvent_mono _ _ _ fun z miss => sound z.1 z.2.1 z.2.2 miss

theorem recover (sound : i.cmp.Sound) (aligned : i.Aligned)
    (α η β : ℝ≥0∞) : i.Recover α η β :=
  fun _ p _ => recoverAt i sound aligned p α η β

end Proofs
