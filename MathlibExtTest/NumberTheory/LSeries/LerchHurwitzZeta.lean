/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.NumberTheory.LSeries.LerchHurwitzZeta

/-! # Tests for Lerch's formulas for the Hurwitz zeta function -/

namespace MathlibExtTest.NumberTheory.LSeries.LerchHurwitzZeta

-- The proved theorem has the wanted statement, word for word.
example (a : ℝ) (ha : 0 < a) :
    let k := Nat.ceil a - 1
    let b := a - (k : ℝ)
    let zeta : ℂ → ℂ := fun s ↦
      HurwitzZeta.hurwitzZeta (b : UnitAddCircle) s -
        ∑ j ∈ Finset.range k, ((b + (j : ℝ) : ℝ) : ℂ) ^ (-s)
    zeta 0 = (1 : ℂ) / 2 - (a : ℂ) ∧
      HasDerivAt zeta ((Real.log (Real.Gamma a) - Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) 0 :=
  MetaMathlibExt.hurwitzZeta_zero_and_deriv a ha

-- `a = 1` recovers `ζ(0) = -1/2` (Mathlib's `riemannZeta_zero`), through the parameter-mod-1 form.
example : HurwitzZeta.hurwitzZeta ((1 : ℝ) : UnitAddCircle) 0 = 1 / 2 - (1 : ℝ) :=
  (MetaMathlibExt.hurwitzZeta_zero_and_deriv_of_le_one one_pos le_rfl).1

-- `a = 1/2`: the value at zero vanishes.
example : HurwitzZeta.hurwitzZeta ((1 / 2 : ℝ) : UnitAddCircle) 0 = 0 := by
  rw [(MetaMathlibExt.hurwitzZeta_zero_and_deriv_of_le_one (by norm_num) (by norm_num)).1]
  push_cast; ring

-- The `a = 1` derivative is consistent with Mathlib's `deriv_riemannZeta_zero`.
example : deriv riemannZeta 0 = ((-Real.log (2 * Real.pi) / 2 : ℝ) : ℂ) := by
  have h := (MetaMathlibExt.hurwitzZeta_zero_and_deriv_of_le_one one_pos le_rfl).2
  rw [show ((1 : ℝ) : UnitAddCircle) = 0 from AddCircle.coe_period (p := (1 : ℝ)),
    HurwitzZeta.hurwitzZeta_zero] at h
  rw [h.deriv, Real.Gamma_one, Real.log_one]
  push_cast; ring

/--
info: 'MetaMathlibExt.hurwitzZeta_zero_and_deriv' depends on axioms: [propext, Classical.choice,
Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MetaMathlibExt.hurwitzZeta_zero_and_deriv

end MathlibExtTest.NumberTheory.LSeries.LerchHurwitzZeta
