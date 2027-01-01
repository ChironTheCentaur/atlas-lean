/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.PolarBoxSystem3D

namespace MathlibExtTest.Analysis.Scattering.PolarBoxSystem3D

open MathlibExt.Analysis.Scattering.PolarBoxSystem3D
open MathlibExt.Analysis.Scattering.PolarBoxFamily3D (famEta family famEta_pos)
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)

/-- Non-vacuity: under the class's `D` ceiling the first branch of `Bx` is reached by every chart
with `c.η ≤ famEta K`, and `famEta K > 0`. -/
example (K : ChartClass)
    (hK : MathlibExt.Analysis.Scattering.BendPositivity3D.DCeiling K.toChartClass) :
    0 < famEta K := famEta_pos hK

/-- In range, `Bx` IS the #1796 family's box data (not the empty system). -/
example (K : ChartClass) (δ : ℝ → ℝ) (c : ChartAt K) (F : ℝ) (hη : c.η ≤ famEta K)
    (hF : 1 ≤ F) :
    Bx K δ c F = (family c hη F (one_pos.trans_le hF) (δ F)).toBoxFamily.toBoxData :=
  Bx_eq δ hη hF

/-- Its index type is the family's kept grid indices. -/
example (K : ChartClass) (δ : ℝ → ℝ) (c : ChartAt K) (F : ℝ) (hη : c.η ≤ famEta K)
    (hF : 1 ≤ F) :
    (Bx K δ c F).ι = (family c hη F (one_pos.trans_le hF) (δ F)).ι := by
  rw [Bx_eq δ hη hF]; rfl

/-- The overlap constant of `hZero` is the cover's `ovlNum = 2673`. -/
example : (MathlibExt.Analysis.Scattering.PolarBoxCover3D.ovlNum : ℝ) = 2673 := by
  norm_num [MathlibExt.Analysis.Scattering.PolarBoxCover3D.ovlNum]

/-- The H-zero input with `F₀ = 1` and `Λ = 2673`: the shape `HZeroBoxes` asks for. -/
example (K : ChartClass) (δ : ℝ → ℝ) (hδ : ∀ F, 1 ≤ F → 0 < δ F) :
    MathlibExt.Analysis.Scattering.HeadlineInputReductions3D.HZeroBoxes K (Bx K δ) :=
  hZeroBoxes_Bx K δ hδ

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxSystem3D.hZeroBoxes_Bx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hZeroBoxes_Bx

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxSystem3D.hZero_Bx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hZero_Bx

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxSystem3D.Bx_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Bx_eq

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxSystem3D.tsum_chi_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tsum_chi_sq_le

end MathlibExtTest.Analysis.Scattering.PolarBoxSystem3D
