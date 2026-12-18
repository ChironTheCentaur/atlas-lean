/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal

Ported to ATLAS from `D4Packing/Marked/TwoClass/Kernels.lean` of the package
`sphere-packing-dimension-4-lean` (doi:10.5281/zenodo.25255650, Apache-2.0), release `v1` of
the deposit (`Downloads.zip` sha256 `48ee4eb0…9580`). Modifications: the file is made a
`module` with its imports renamed to their ATLAS paths, `maxHeartbeats` options are removed and
long lines are wrapped; any other change is listed in the PR's `patches/`.
-/

module

public import Mathlib

@[expose] public section

set_option autoImplicit false

/-!
# The kernels `U_k` and `H_k`

The Chebyshev polynomials of the second kind `Uk` (`Z_k = U_k/(k + 1)`) and the polynomials `Hk`
(the `H_k` of Section 4.1), by their recurrences.
-/

namespace D4Packing.TwoClass

/-- The Chebyshev polynomials of the second kind: `U_0 = 1`, `U_1 = 2x`,
`U_{k+2} = 2x U_{k+1} − U_k`. -/
def Uk : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => 2 * x
  | k + 2, x => 2 * x * Uk (k + 1) x - Uk k x

/-- The polynomials `H_k` of Section 4.1, by the recurrence `H_0 = 1`, `H_1 = z − xy` and
`(k + 2) H_{k+2} = (2k + 3)(z − xy) H_{k+1} − (k + 1)(1 − x²)(1 − y²) H_k`. -/
noncomputable def Hk : ℕ → ℝ → ℝ → ℝ → ℝ
  | 0, _, _, _ => 1
  | 1, x, y, z => z - x * y
  | k + 2, x, y, z =>
    ((2 * k + 3) * (z - x * y) * Hk (k + 1) x y z - (k + 1) *
        ((1 - x ^ 2) * (1 - y ^ 2)) * Hk k x y z) / (k + 2)

end D4Packing.TwoClass
