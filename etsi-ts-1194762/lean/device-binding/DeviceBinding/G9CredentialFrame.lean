-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0

import DeviceBinding.G9FirstAcceptingProbability
import Socket.Credential.BbsGame

/-! # The existing BBS checked record and the abstract credential frame

Both sides select the same first matching raw record. All plugin openings,
including each blinding, and all witnesses are the actual public returns. -/

open OracleComp OracleSpec ENNReal
namespace Socket.Credential.Bbs
open Star FirstAccepting


variable {F G Msg H Chal Out : Type} {L P : ℕ}
  [Field F] [AddCommGroup G] [Module F G]
  {Stmt Proof Commit : Fin (P+1) → Type}
  {S : StarSetting (P+1) Stmt Proof Commit H Chal Out} {I : Issuer F G L}
  (X : PairSocket F G L P S I)

variable (enc : Msg → F) (admitRaw : (Fin L → Msg) → Prop)
  (disclosed : Out → List (Fin L × Msg))


local notation "Y" => adapter X enc admitRaw disclosed

theorem checked_iff (hwired : X.Wired) (hdom : DomOK X)
    (k : I.K) (log : List (Fin L → Msg)) (o : Out) (π : ∀ i, Proof i)
    (hok : S.ok o = true) (hpk : X.pkOf (S.stmt 0 o) = I.pk k) :
    RecoveryChecked X enc admitRaw disclosed k log o π ↔
      (Y).frame.Returned k o ((Y).core o (π 0)) ((Y).read o π) log := by
  classical
  have ctx : X.dom (S.stmt 0 o) = I.dom (I.pk k) := (hdom o hok).trans (congrArg _ hpk)
  constructor
  · rintro ⟨M,ops,A,e,found,mem,adm,core,sig,disc,opens,ordered,plugins⟩
    let v : Vector F L (scheme X).Auth := ⟨ops,enc ∘ M,(A,e)⟩
    have result : (Y).core o (π 0) = .inl v := by
      change fromCore X (X.coreRes o (π 0)) = _
      rw [core]
      rfl
    have scan : (Y).frame.scan log v.values = some M := by
      unfold recoveryRecord at found
      rw [core] at found
      exact found
    have aligned : (Y).frame.Aligned o v ((Y).read o π) := by
      intro p
      obtain ⟨a,w,hp,ha,hv,hr⟩ := plugins p
      refine ⟨a,w,hp,ha,hv,?_,fun _ => hr⟩
      change List.Forall₂ (Opens X.pg) ((X.meaning p).commits (S.stmt p.succ o)) a
      rw [(hwired o hok p).2,ha]
      exact forall₂_wire opens (hwired o hok p).1
    refine ⟨v,M,result,scan,mem,adm,⟨disc,?_⟩,v,result,?_,rfl,sig,aligned,?_⟩
    · intro p
      obtain ⟨a,w,hp,_,hv,hopen,_⟩ := aligned p
      obtain ⟨a',w',hp',_,_,hr⟩ := plugins p
      have eq : (Y).read o π p = .inl (a',w') := hp'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj (hp.symm.trans eq))
      exact ⟨a,w,hv,hopen,hr⟩
    · rw [result]
      refine ⟨opens,ordered,fun a ha => congrArg enc (disc a ha),?_⟩
      change SigEq X.sg (X.dom (S.stmt 0 o)) (I.sk k) (enc ∘ M) A e
      rw [ctx]
      exact sig
    · intro p
      obtain ⟨a,w,hp,_,_,hr⟩ := plugins p
      exact ⟨a,w,hp,hr⟩
  · rintro ⟨v,M,result,scan,mem,adm,⟨disc,_⟩,v',res',hc,values,sig,aligned,ok⟩
    rw [res'] at hc
    obtain rfl := Sum.inl.inj (result.symm.trans res')
    change fromCore X (X.coreRes o (π 0)) = Sum.inl v at result
    cases core : X.coreRes o (π 0) with
    | key b => rw [core] at result; contradiction
    | genRel b => rw [core] at result; contradiction
    | sig ops m A e =>
      rw [core] at result
      cases result
      change m = enc ∘ M at values
      subst m
      refine ⟨M,ops,A,e,?_,mem,adm,core,sig,disc,?_,?_,?_⟩
      · unfold recoveryRecord
        rw [core]
        exact scan
      · exact hc.1
      · exact hc.2.1
      · intro p
        obtain ⟨a,w,hp,ha,hv,_⟩ := aligned p
        obtain ⟨a',w',hp',hr⟩ := ok p
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj (hp.symm.trans hp'))
        exact ⟨a,w,hp,ha,hv,hr⟩

end Socket.Credential.Bbs
