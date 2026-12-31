/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D`
-/

namespace MathlibExtTest.WeightedLaunchKernel3D

open MeasureTheory MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D
open MathlibExt.Analysis.Scattering.LaunchKernelCoV3D (launchKernel)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (frozenExp frozenPsi frozenAmp)
open MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D (frozenNormalKernel)

/-- SUV's leading weight `-½` freezes to `-½ · frozenNormalKernel` at `Δ = (0, 1, 0)`. -/
example (F S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (z : EuclideanSpace ℝ (Fin 3)) :
    launchKernel (fun _ => 1) (frozenExp 1 1 0 z) (frozenPsi 1 1 0 z)
        (fun q => (fun _ => (-1 / 2 : ℝ)) q * frozenAmp F S χ 1 1 0 i j q) (z + !₂[0, 1, 0]) =
      (-1 / 2) * frozenNormalKernel F 1 1 0 S χ i j !₂[0, 1, 0] :=
  frozen_weighted_const F S χ 1 1 0 i j _ _ z _ (by simp) rfl rfl

/-- Control: the sheet-odd multiplier `sign s` freezes to `0`, not to a multiple of the model. -/
example (F S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (z : EuclideanSpace ℝ (Fin 3)) :
    launchKernel (fun _ => 1) (frozenExp 1 1 0 z) (frozenPsi 1 1 0 z)
        (fun q => Real.sign q.2.2 * frozenAmp F S χ 1 1 0 i j q) (z + !₂[0, 1, 0]) = 0 :=
  frozen_weighted_odd F S χ 1 1 0 i j _ z _ (by simp) (sign_sheet_odd 1 1 0 z _ (by simp))

/-- Control: the region cut breaks the identity (`1 ≠ 0`). -/
example :
    ∫ t in (0 : ℝ)..1, (1 : ℝ) * (2 - 2 * t) ≠ -∫ t in (0 : ℝ)..1, (0 : ℝ) * (t * (2 - t)) := by
  rw [cut_breaks_ibp.1, cut_breaks_ibp.2]; norm_num

/-- info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.launchKernel_weight_split' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms launchKernel_weight_split

/-- info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.abs_launchKernel_mul_le' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_launchKernel_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.integral_weighted_system_eq_kernel'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_weighted_system_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.abs_launchKernel_phaseWeight_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms abs_launchKernel_phaseWeight_sub_le

/-- info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.frozen_weighted_launchKernel_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_weighted_launchKernel_eq

/-- info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.frozen_weighted_const' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_weighted_const

/-- info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.sign_sheet_odd' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sign_sheet_odd

/-- info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.weighted_ibp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weighted_ibp

/-- info: 'MathlibExt.Analysis.Scattering.WeightedLaunchKernel3D.cut_breaks_ibp' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cut_breaks_ibp

end MathlibExtTest.WeightedLaunchKernel3D
