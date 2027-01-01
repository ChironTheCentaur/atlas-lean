/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D`
-/

namespace MathlibExtTest.BoxKernelFactorCompare3D

open MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D

/-- Two factors, `f = (2, 3)`, `g = (2, 2)`, envelope `(2, 3)`, relative error `η = 1/3`:
the telescoping bound `n η ∏ G = 2 · (1/3) · 6 = 4` covers `|6 − 4| = 2`. -/
example : |∏ i ∈ (Finset.univ : Finset (Fin 2)), ![(2 : ℝ), 3] i -
    ∏ i ∈ (Finset.univ : Finset (Fin 2)), ![(2 : ℝ), 2] i| ≤
      (Finset.univ : Finset (Fin 2)).card * (1 / 3) *
        ∏ i ∈ (Finset.univ : Finset (Fin 2)), ![(2 : ℝ), 3] i :=
  abs_prod_sub_prod_le _ (by norm_num)
    (fun i _ => by fin_cases i <;> norm_num) (fun i _ => by fin_cases i <;> norm_num)
    (fun i _ => by fin_cases i <;> norm_num)

/-- The constant is `n B max C₀ (n C₁ + C₂)`. -/
example : factorConst 2 1 1 1 1 = 6 := by norm_num [factorConst]

/-- info:
'MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D.factor_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms factor_bounds

/-- info:
'MathlibExt.Analysis.Scattering.BoxKernelFactorCompare3D.two_sheet'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms two_sheet

end MathlibExtTest.BoxKernelFactorCompare3D
