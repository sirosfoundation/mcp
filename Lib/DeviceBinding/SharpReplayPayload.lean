-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.SharpReplayNative

/-! DATE address recovery across different requests. The interval bounds
and plugin metadata are encoded in the real framed fields. The position
is determined only because this typed Sharp port has one commitment. -/

namespace DeviceBinding.SharpDate.Replay
open AcceptedTranscript AcceptedTranscript.G2 Star Socket
open Socket.Credential.BbsSharp
set_option exponentiation.threshold 1024
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open ScalarPluginTranscript

private theorem uint_inj {w x y : Nat} {b : w < 256 ^ 4}
    (hx : x < 256 ^ w) (hy : y < 256 ^ w)
    (h : uintField w x b = uintField w y b) : x = y := by
  have E := congrArg (fun z : PluginField => unsigned z.val) h
  change unsigned (frameUint w x) = unsigned (frameUint w y) at E
  rwa [unsigned_frameUint _ _ hx, unsigned_frameUint _ _ hy] at E

private theorem fields_eq {l r : List (String × PluginField)}
    (h : encode "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge" l =
      encode "ETSI-TS-119-476-2/BBS-CD/1/date-range/challenge" r)
    (labels : l.map Prod.fst = r.map Prod.fst) : l = r :=
  encode_inj _ labels h

theorem payload_request {d e : Request} {s t : DateRangePortStatement}
    {a : DateRangePortFirst d.digitCount} {b : DateRangePortFirst e.digitCount}
    (h : d.payload s a = e.payload t b) : d = e := by
  unfold DateRangePortConfig.payload at h
  have fields := fields_eq h (by
    trans ["plugin","plugin_index","attribute","params","env","nonce","lo","hi","D","Di","A","B"]
    · rfl
    · rfl)
  have pick (i : ℕ) :=
    congrArg (fun l : List (String × PluginField) => (l[i]?).map Prod.snd) fields
  have idx : d.context.index = e.context.index := by
    apply Fin.ext
    apply uint_inj (w := 2) (b := by decide)
      (d.context.index.isLt.trans_le (by decide)) (e.context.index.isLt.trans_le (by decide))
    exact Option.some.inj (pick 1)
  have name : d.context.attributeName = e.context.attributeName := Option.some.inj (pick 2)
  have args : d.context.params = e.context.params := Option.some.inj (pick 3)
  have ctx : d.context = e.context := by
    exact congrArg₂ (ScalarPluginContext.mk d.context.index) name args |>.trans
      (congrArg (fun i => ScalarPluginContext.mk i e.context.attributeName e.context.params) idx)
  have lo : d.lo = e.lo := by
    apply uint_inj (w := 4) (b := by decide)
      ((d.interval.trans d.bounds).trans_le (by decide))
      ((e.interval.trans e.bounds).trans_le (by decide))
    exact Option.some.inj (pick 6)
  have hi : d.hi = e.hi := by
    apply uint_inj (w := 4) (b := by decide)
      (d.bounds.trans_le (by decide)) (e.bounds.trans_le (by decide))
    exact Option.some.inj (pick 7)
  have pos : d.position = e.position := Subsingleton.elim _ _
  clear fields pick h a b
  cases d
  cases e
  cases ctx
  cases pos
  cases lo
  cases hi
  rfl

theorem payload_eq_iff {d e : Request} {s t : DateRangePortStatement}
    {a : DateRangePortFirst d.digitCount} {b : DateRangePortFirst e.digitCount} :
    d.payload s a = e.payload t b ↔ d = e ∧ s = t ∧ HEq a b := by
  constructor
  · intro h
    obtain rfl := payload_request h
    have H := d.payload_inj h
    exact ⟨rfl,H.1,heq_of_eq H.2⟩
  · rintro ⟨rfl,rfl,E⟩
    rw [eq_of_heq E]

end DeviceBinding.SharpDate.Replay
