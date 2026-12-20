-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpHonestCommonTimeout

/-! Public inputs of one simulated presentation. A single parameter
record determines the requested nonce sampler, prior and range. The
digest rule is supplied explicitly. The coin is drawn internally.
The challenger can still retain the issuer exponent in its output. -/

namespace DeviceBinding.SharpDate.Privacy
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential Socket.Credential.BbsSharp OracleComp OracleSpec
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
open ENNReal Session

open Honest (Table)

open Sampled Honest.Online

@[ext] structure PublicInput where
  params : Parameters
  cyclic : Function.Bijective (fun z : BLSScalar => z • params.pg.Y1)
  request : Request
  digest : Digest
  nonce : ProbComp PluginNonce
  initial : Table

namespace PublicInput

variable (u : PublicInput)

/-- Fill the existing scope interface with the single actual request.
Its values at other parameters are immaterial to this invocation. -/
def fixed : Scope :=
  ⟨fun _ => u.request,u.digest,fun _ => u.nonce,fun _ => u.initial⟩

noncomputable def direct [DecidableEq Address] : ProbComp (BLSScalar × Published) :=
  coinPublish u.fixed u.params <$> (($ᵗ BLSScalar) >>= fun e =>
    Prod.mk e <$> Coin.simulate u.params u.request u.digest u.cyclic u.nonce u.initial e)

noncomputable def capped (K : Timeout.Kernel) (t : ℕ) :
    ProbComp (BLSScalar × Option Published) :=
  Timeout.atIssuer u.fixed K t u.params u.cyclic

/-- Only the post-issuance part of the common experiment. Its caller
supplies the decision that both earlier requests succeeded. -/
noncomputable def after (K : Timeout.Kernel) (t : ℕ) (proceed : Bool) :
    ProbComp Common.Capped.Output :=
  Common.Capped.after u.params u.request u.digest u.cyclic u.nonce u.initial K t proceed

variable {Raw Other : Type} (s s' : Scope) (R : Registration Raw) (Q : Registration Other)

def atPoint (issuer : BlsG1) : PublicInput :=
  let p := R.forIssuer issuer
  ⟨p,R.cyclic,s.range p,s.hash,s.nonce p,s.prior p⟩

theorem coin_factor [DecidableEq Address] (issuer : BlsG1) :
    coinSimAt s R issuer = (atPoint s R issuer).direct := rfl

variable (K : Timeout.Kernel) (t : ℕ)

theorem capped_factor (issuer : BlsG1) :
    Timeout.atIssuer s K t (R.forIssuer issuer) R.cyclic =
      (atPoint s R issuer).capped K t := rfl

theorem after_factor (issuer : BlsG1) (proceed : Bool) :
    let p := R.forIssuer issuer
    Common.Capped.after p (s.range p) s.hash R.cyclic (s.nonce p) (s.prior p) K t proceed =
      (atPoint s R issuer).after K t proceed := rfl

structure Same (p q : Parameters) : Prop where
  params : p = q
  request : s.range p = s'.range q
  digest : s.hash = s'.hash
  nonce : s.nonce p = s'.nonce q
  initial : s.prior p = s'.prior q

variable (issuer other : BlsG1)
    (eq : Same s s' (R.forIssuer issuer) (Q.forIssuer other))

include eq

theorem input_eq : atPoint s R issuer = atPoint s' Q other :=
  PublicInput.ext eq.params eq.request eq.digest eq.nonce eq.initial

theorem coin_eq [DecidableEq Address] :
    coinSimAt s R issuer = coinSimAt s' Q other :=
  congrArg (fun z => z.direct) (input_eq s s' R Q issuer other eq)

theorem capped_eq :
    Timeout.atIssuer s K t (R.forIssuer issuer) R.cyclic =
      Timeout.atIssuer s' K t (Q.forIssuer other) Q.cyclic :=
  congrArg (fun z => z.capped K t) (input_eq s s' R Q issuer other eq)

theorem after_eq (proceed : Bool) :
    let p := R.forIssuer issuer
    let q := Q.forIssuer other
    Common.Capped.after p (s.range p) s.hash R.cyclic (s.nonce p) (s.prior p) K t proceed =
      Common.Capped.after q (s'.range q) s'.hash Q.cyclic (s'.nonce q) (s'.prior q) K t proceed :=
  congrArg (fun z => z.after K t proceed) (input_eq s s' R Q issuer other eq)

end PublicInput

end DeviceBinding.SharpDate.Privacy
