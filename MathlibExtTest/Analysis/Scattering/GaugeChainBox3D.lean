/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.GaugeChainBox3D

/-!
# Tests for `GaugeChainBox3D` (the chain-rule identity for the true `d_F`, 4f C1)
-/

namespace MathlibExtTest.Analysis.Scattering.GaugeChainBox3D

open MathlibExt.Analysis.Scattering.GaugeChainBox3D
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (modelChart Vec3C)
open MathlibExt.Analysis.Scattering.ScatCommutatorBound3D (boxMap boxMap_zero)

/-- Non-vacuity: every hypothesis of `chain_dsF` holds for the model chart, the box
`b = (-2, 0)` at `Z = 0` and the constant transport factor `s = 1`. -/
example (F : ℝ) (w : E3 → Vec3C)
    (hw : ∀ l, DifferentiableAt ℝ (fun z => w z l) (boxMap ((-2 : ℝ), 0) 0)) (k : Fin 6) :
    ∃ R : ℂ, ((1 : ℝ) : ℂ) * (modelChart 0 0 0).dsF F w (boxMap ((-2 : ℝ), 0) 0) k = R := by
  have hz : boxMap ((-2 : ℝ), 0) 0 0 = -2 := by rw [boxMap_zero]; norm_num
  refine ⟨_, chain_dsF (ch := modelChart 0 0 0) (s := fun _ => 1) (by norm_num)
    (differentiableAt_const _) one_ne_zero ?_ ?_ hw k⟩
  · have h0 : (boxMap ((-2 : ℝ), 0) 0) 0 ≠ 0 := by rw [hz]; norm_num
    show DifferentiableAt ℝ (fun z : E3 => -(z 0)⁻¹) _
    have hp : DifferentiableAt ℝ (fun z : E3 => z 0) (boxMap ((-2 : ℝ), 0) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).differentiableAt
    exact (hp.inv h0).neg
  · show -((boxMap ((-2 : ℝ), 0) 0) 0)⁻¹ ≠ 0
    rw [hz]; norm_num

/-- The inverse box map is a right inverse of its linear part. -/
example (V : E3) : MathlibExt.Analysis.Scattering.ScatCommutatorBound3D.boxLin ((3 : ℝ), 0)
    (boxLinInv ((3 : ℝ), 0) V) = V := boxLin_boxLinInv (by norm_num) V

/--
info: 'MathlibExt.Analysis.Scattering.GaugeChainBox3D.boxLin_boxLinInv'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms boxLin_boxLinInv

/--
info: 'MathlibExt.Analysis.Scattering.GaugeChainBox3D.fderiv_exp_smul'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_exp_smul

/--
info: 'MathlibExt.Analysis.Scattering.GaugeChainBox3D.fderiv_boxMap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_boxMap

/--
info: 'MathlibExt.Analysis.Scattering.GaugeChainBox3D.fderiv_tr'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_tr

/--
info: 'MathlibExt.Analysis.Scattering.GaugeChainBox3D.chain_dsF'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_dsF

/--
info: 'MathlibExt.Analysis.Scattering.GaugeChainBox3D.chain_dsF_dev'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chain_dsF_dev

end MathlibExtTest.Analysis.Scattering.GaugeChainBox3D
