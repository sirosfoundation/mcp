-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Socket.Credential.PublicParameters

/-! # Simulated setup before the public request

Sample the old simulated setup and the additional setup independently.
After the request, use only those outputs and the old simulator's public
response. The old simulator may generate its whole response jointly. -/

namespace Socket.Credential.Independent.Increment
open OracleComp OracleSpec

variable {U S X Y Z : Type}
    (init : ProbComp U) (extra : ProbComp S) (showOld : U → ProbComp X)
    (showNew : S → U → X → ProbComp Y) (pack : U → X → S → Y → Z)

def early : ProbComp Z := do
  let u ← init
  let s ← extra
  let x ← showOld u
  pack u x s <$> showNew s u x

def later (v : U × X) : ProbComp Z := do
  let s ← extra
  pack v.1 v.2 s <$> showNew s v.1 v.2

theorem setup_first :
    early init extra showOld showNew pack =ᵈ
      (packet init showOld >>= later extra showNew pack) := by
  simp only [early,later,packet,bind_assoc,bind_map_left]
  refine EvalDistEq.bind_right _ fun u => ?_
  exact EvalDistEq.bind_bind_swap _ _ _

end Socket.Credential.Independent.Increment
