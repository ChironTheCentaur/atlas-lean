/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch.Defs

/-!
# The rounding-search certificate of Lemma D.6: checks on the ported definitions

`RoundingSearch.Defs` has definitions only. The examples check, in the kernel, the facts the
package proves about its pattern tables (`class2_symm`, `class2_diag`, `class18_symm`,
`class18_diag`) on the reflowed tables, and that the two hypotheses unfold to `CoverCheck`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.Defs

open MathlibExt.Geometry.SpherePackingDimensionFour.RoundingSearch

/-- The 28 patterns are symmetric. -/
example : ∀ c i j, class2 c i j = class2 c j i := by decide +kernel

/-- The 28 patterns have diagonal `2`. -/
example : ∀ c i, class2 c i i = 2 := by decide +kernel

/-- The 4 patterns at `18/100` are symmetric. -/
example : ∀ c i j, class18 c i j = class18 c j i := by decide +kernel

/-- The 4 patterns at `18/100` have diagonal `2`. -/
example : ∀ c i, class18 c i i = 2 := by decide +kernel

/-- The off-diagonal letters of the 28 patterns are `-1`, `0` or `1`. -/
example : ∀ c i j, i ≠ j → class2 c i j = -1 ∨ class2 c i j = 0 ∨ class2 c i j = 1 := by
  decide +kernel

/-- The two hypotheses of the package, as stated. -/
example : C26CoverCheck = CoverCheck class2 (13 / 50) := rfl
example : C18CoverCheck = CoverCheck class18 (18 / 100) := rfl

/-- `β₁₂ = E₀`, so the eigenvalue discards at level 12 compare with `8 E₀`. -/
example : beta (18 / 100) 12 = 18 / 100 := by norm_num [beta]

end MathlibExtTest.Geometry.SpherePackingDimensionFour.RoundingSearch.Defs
