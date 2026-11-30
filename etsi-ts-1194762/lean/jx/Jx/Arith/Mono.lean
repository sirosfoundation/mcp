-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import Jx.ForkB.Bound

/-!
# 4.1 Arithmetic of the fork loss

`fb Q hInv x = x (x/Q − hInv)` unfolds by definition (`fb_eq`); it is monotone (`fbMonotone`,
2.2b), so two forks compose: if `fb ε ≤ a` and `fb a ≤ b` then `fb (fb ε) ≤ b` (`fb_fb_le`).
-/

namespace Jx

/-- `fb` unfolded. -/
theorem fb_eq (Q hInv x : ENNReal) : fb Q hInv x = x * (x / Q - hInv) := rfl

/-- **Two forks compose.** -/
theorem fb_fb_le {Q hInv x a b : ENNReal} (hxa : fb Q hInv x ≤ a) (hab : fb Q hInv a ≤ b) :
    fb Q hInv (fb Q hInv x) ≤ b :=
  (fbMonotone Q hInv hxa).trans hab

end Jx
