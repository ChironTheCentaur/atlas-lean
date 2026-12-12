/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.DiasDaSilvaHamidoune

@[expose] public section

namespace MathlibExtTest.Combinatorics.Additive.DiasDaSilvaHamidoune

-- The progression `{0, 1, 2, 3, 4}` in `ℤ/13` has restricted `3`-sums `{3, …, 9}`: the bound
-- `3 · 5 - 3² + 1 = 7` is attained.
example : (MetaMathlibExt.restrictedSumset 3 ({0, 1, 2, 3, 4} : Finset (ZMod 13))).card = 7 := by
  decide

example : min 13 (3 * ({0, 1, 2, 3, 4} : Finset (ZMod 13)).card - 3 ^ 2 + 1) ≤
    (MetaMathlibExt.restrictedSumset 3 ({0, 1, 2, 3, 4} : Finset (ZMod 13))).card :=
  MetaMathlibExt.dias_da_silva_hamidoune (by decide) _ ⟨0, by simp⟩ 3 (by decide) (by decide)

-- When `hk - h² + 1 > p` the bound is `p`: every element of `ℤ/5` is a sum of two distinct
-- elements of `{0, 1, 2, 3}`.
example : (MetaMathlibExt.restrictedSumset 2 ({0, 1, 2, 3} : Finset (ZMod 5))).card = 5 := by
  decide

example : min 5 (2 * ({0, 1, 2, 3} : Finset (ZMod 5)).card - 2 ^ 2 + 1) ≤
    (MetaMathlibExt.restrictedSumset 2 ({0, 1, 2, 3} : Finset (ZMod 5))).card :=
  MetaMathlibExt.dias_da_silva_hamidoune (by decide) _ ⟨0, by simp⟩ 2 (by decide) (by decide)

-- `h = |A|`: the only sum of all of `A`, and the bound is `1`.
example : min 7 (3 * ({1, 2, 4} : Finset (ZMod 7)).card - 3 ^ 2 + 1) ≤
    (MetaMathlibExt.restrictedSumset 3 ({1, 2, 4} : Finset (ZMod 7))).card :=
  MetaMathlibExt.dias_da_silva_hamidoune (by decide) _ ⟨1, by simp⟩ 3 (by decide) (by decide)

end MathlibExtTest.Combinatorics.Additive.DiasDaSilvaHamidoune
