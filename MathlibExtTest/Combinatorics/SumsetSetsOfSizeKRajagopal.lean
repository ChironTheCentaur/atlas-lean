/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import WantedExt.Combinatorics.SumsetSetsOfSizeKWanted

/-! # Tests for Rajagopal's family of missing sumset sizes -/

set_option autoImplicit false

namespace MathlibExtTest.SumsetSetsOfSizeKRajagopal

open scoped Pointwise in
example {G : Type*} [AddCommGroup G] [IsAddTorsionFree G] [DecidableEq G]
    (h k ℓ : ℕ) (hℓ : ℓ + 3 ≤ min h k) (A : Finset G) (hA : A.card = k) :
    (h • A).card ∉
      Set.Icc (h * k - h + 1 + ℓ * h + 1) (h * k - h + 1 + ℓ * h + (h - 2 - ℓ)) :=
  MetaMathlibExt.card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree h k ℓ hℓ A hA

/--
info: 'MetaMathlibExt.card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MetaMathlibExt.card_nsmul_notMem_Icc_add_mul_of_isAddTorsionFree

end MathlibExtTest.SumsetSetsOfSizeKRajagopal
