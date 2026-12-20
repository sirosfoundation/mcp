-- Copyright (c) 2026 The SIROS Foundation
-- SPDX-License-Identifier: Apache-2.0
import DeviceBinding.P256

/-! # The registered P-256 generator's order -/

namespace DeviceBinding

set_option maxHeartbeats 450000 in
/-- The registered generator is annihilated by the registered scalar modulus. -/
theorem p256Generator_nsmul_order : p256Order • p256Generator = 0 := by decide +kernel

/-- The registered generator has the full prime order. -/
theorem p256Generator_order : addOrderOf p256Generator = p256Order :=
  addOrderOf_eq_prime p256Generator_nsmul_order p256Generator_ne_zero

end DeviceBinding
