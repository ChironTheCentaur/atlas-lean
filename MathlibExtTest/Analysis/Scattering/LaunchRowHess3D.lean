/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchRowHess3D
import MathlibExt.Analysis.Scattering.LaunchBoxCurved3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchRowHess3D`

Non-vacuity with numbers: at the curved box `curvPsi 1`, `z = 0`, `Δ = k = h = e₁`, `a = 1/2`,
`t = 2⁻²²` (`M₂ = 16`, `M₃ = 0`), row `1` of the Hessian error is `≤ 16 t ≤ 1/100000`.
-/

namespace MathlibExtTest.LaunchRowHess3D

open MathlibExt.Analysis.Scattering.LaunchRowHess3D
open MathlibExt.Analysis.Scattering.LaunchBoxCurved3D (curvPsi curved_boxHyp)
open MathlibExt.Analysis.Scattering.LaunchBoxFlat3D (Δ₁)
open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D (boxU'' frozenV'')
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRowHess3D.box_hess_row_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_hess_row_le

/-- **The Hessian row bound at a curved box, with numbers.** -/
example : |(boxU'' (curvPsi 1) 0 (1 / 2) (1 / 4194304) Δ₁ Δ₁ Δ₁ -
    frozenV'' (ownA₁ (1 / 2) (curvPsi 1) 0) (ownA₂ (1 / 2) (curvPsi 1) 0)
      (ownB (1 / 2) (curvPsi 1) 0) Δ₁ Δ₁) 1| ≤ 1 / 100000 := by
  have hB := curved_boxHyp 1 0 Δ₁ (a := 1 / 2) (t := 1 / 4194304) (by norm_num) (by norm_num)
    (by norm_num)
  have h := box_hess_row_le hB.ha hB.ht hB.hat hB.hM₂ hB.hψ hB.hM₃ Δ₁ Δ₁ 1 (by decide)
  have hΔ : ‖Δ₁‖ = 1 := by simp [Δ₁]
  refine h.trans ?_
  rw [hΔ]
  norm_num

end MathlibExtTest.LaunchRowHess3D
