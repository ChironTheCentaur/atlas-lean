/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchConeDeriv3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchConeDeriv3D`

Non-vacuity: `norm_fderiv_prod_gauss_le` for the two factors `g₀(x) = x`, `g₁ ≡ 2` on `ℝ` at
`x = 1`, with `k₀ = 0`, sizes `b = (1, 2)` and derivative sizes their own norms.
-/

namespace MathlibExtTest.LaunchConeDeriv3D

open MathlibExt.Analysis.Scattering.LaunchConeDeriv3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeDeriv3D.norm_fderiv_prod_gauss_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_fderiv_prod_gauss_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchConeDeriv3D.norm_fderiv_prod_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_fderiv_prod_le

theorem hg : ∀ i ∈ (Finset.univ : Finset (Fin 2)),
    HasFDerivAt (![fun x : ℝ => x, fun _ => 2] i)
      (![ContinuousLinearMap.id ℝ ℝ, 0] i) (1 : ℝ) := by
  intro i _
  fin_cases i
  · exact hasFDerivAt_id _
  · exact hasFDerivAt_const _ _

example := norm_fderiv_prod_gauss_le (k₀ := 0) (b := ![1, 2])
  (b' := fun i => ‖(![ContinuousLinearMap.id ℝ ℝ, 0] : Fin 2 → ℝ →L[ℝ] ℝ) i‖)
  (Finset.mem_univ _) hg (fun i _ => by fin_cases i <;> simp) (fun i _ => le_rfl)

end MathlibExtTest.LaunchConeDeriv3D
