/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D`
-/

namespace MathlibExtTest.LaunchKernelFrozen3D

open MeasureTheory MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D

/-- The frozen exponential map is a shear: its Jacobian is `1` at every point. -/
example (z w : EuclideanSpace ℝ (Fin 3)) : (fderiv ℝ (frozenExp 1 2 0 z) w).det = 1 :=
  det_fderiv_frozenExp 1 2 0 z w

/-- The (b') box map with `a = 1` is the square box map of `KernelToBox3D`. -/
example (t : ℝ) (c : EuclideanSpace ℝ (Fin 3)) :
    boxMapA 1 t c = MathlibExt.Analysis.Scattering.KernelToBox3D.boxMap t c :=
  boxMapA_one t c

/-- Control: the frozen identity at the off-axis point `Δ = (0, 1, 0)`. -/
example (F S : ℝ) (χ : ℝ → ℝ) (i j : Fin 6) (z : EuclideanSpace ℝ (Fin 3)) :
    MathlibExt.Analysis.Scattering.LaunchKernelCoV3D.launchKernel (fun _ => 1) (frozenExp 1 1 0 z)
        (frozenPsi 1 1 0 z) (frozenAmp F S χ 1 1 0 i j) (z + !₂[0, 1, 0]) =
      MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D.frozenNormalKernel
        F 1 1 0 S χ i j !₂[0, 1, 0] :=
  frozen_launchKernel_eq F S χ 1 1 0 i j z _ (by simp)

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.integral_boxMapA' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_boxMapA

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.integral_kernel_boxMapA' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms integral_kernel_boxMapA

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.boxMapA_one' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms boxMapA_one

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.frozenPsi_frozenExp' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozenPsi_frozenExp

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.fderiv_bendQ_e0' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fderiv_bendQ_e0

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.det_fderiv_frozenExp' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms det_fderiv_frozenExp

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.frozenAmp_cylInv' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozenAmp_cylInv

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.frozen_weight_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_weight_eq

/-- info: 'MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D.frozen_launchKernel_eq' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_launchKernel_eq

end MathlibExtTest.LaunchKernelFrozen3D
