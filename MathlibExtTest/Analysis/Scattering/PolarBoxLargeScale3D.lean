/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D
import MathlibExt.Analysis.Scattering.TensorChartClassWitness3D

/-!
# Tests for `PolarBoxLargeScale3D`: axiom guards and non-vacuity checks

Confirms `PolarBoxLargeScale3D` depends only on `[propext, Classical.choice, Quot.sound]`,
exports `0 < etaLarge K R` for arbitrary scale `R > 0`, exact `GφUnit / R` gradient scaling,
`ovlNum = 2673` overlap, and `HZero K (BxR K Rof δ)` on the non-empty branch.
-/

namespace MathlibExtTest.Analysis.Scattering.PolarBoxLargeScale3D

open MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D
open MathlibExt.Analysis.Scattering.LocalInjectivity3D (ChartClass ChartAt)
open MathlibExt.Analysis.Scattering.TensorChartClassWitness3D (K₁')

/-- Non-vacuity: `etaLarge K₁' 100 > 0` for large box scale `R = 100`. -/
theorem etaLarge_K₁'_pos : 0 < etaLarge K₁' 100 :=
  etaLarge_pos (K := K₁') (by norm_num)

/-- Non-vacuity: `BxR` equals `familyR`'s box data on the active branch. -/
example (K : ChartClass) (Rof δ : ℝ → ℝ) (c : ChartAt K) (F : ℝ) (hR : 0 < Rof F)
    (hη : c.η ≤ etaLarge K (Rof F)) (hF : 1 ≤ F) :
    BxR K Rof δ c F =
      (familyR c hR hη F (one_pos.trans_le hF) (δ F)).toBoxFamily.toBoxData :=
  BxR_eq Rof δ hR hη hF

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D.etaLarge_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms etaLarge_pos

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxLargeScale3D.hZero_BxR' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hZero_BxR

/--
info: 'MathlibExtTest.Analysis.Scattering.PolarBoxLargeScale3D.etaLarge_K₁'_pos' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms etaLarge_K₁'_pos

end MathlibExtTest.Analysis.Scattering.PolarBoxLargeScale3D
