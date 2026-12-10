/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.D4PackingLowerBound
public import WantedExt.Geometry.SpherePackingDensityFourWanted

/-!
# The `D₄` packing lower bound: API checks

Consumers with the exact binders of the public statements, the closed Wanted entry, and an
axiom audit of every public declaration.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.D4PackingLowerBound

open MathlibExt.Geometry.D4PackingLowerBound
open MathlibExt.Geometry.SpherePackingDensityFourWanted

noncomputable section

/-- The short vector `(1,1,0,0)` of `D₄` has squared length `2`. -/
example : (2 : ℤ) ≤ ∑ i, (![1, 1, 0, 0] : Fin 4 → ℤ) i ^ 2 :=
  d4_two_le_sum_sq _ (by decide) ⟨1, by decide⟩

/-- The `D₄` packing has radius `√2/2` and centers `D₄`. -/
example : d4Packing.radius = Real.sqrt 2 / 2 ∧ d4Packing.centers = d4Set := ⟨rfl, rfl⟩

/-- The `D₄` packing has upper density at least `π²/16`. -/
example : ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ upperDensity d4Packing :=
  upperDensity_d4Packing_ge

/-- The Wanted entry, now a theorem, is the statement proved here (by `rfl` unfolding). -/
example : lowerBound_dLOV2014 := pi_sq_div_sixteen_le_spherePackingDensity4

example : lowerBound_dLOV2014 := lowerBound_dLOV2014_wanted

#print axioms d4_two_le_sum_sq
#print axioms sqrt_two_le_dist
#print axioms d4Packing
#print axioms volume_cell
#print axioms norm_le_three_of_mem_cell
#print axioms exists_d4_sub_mem_cell
#print axioms finiteRadiusDensity_d4_ge
#print axioms upperDensity_d4Packing_ge
#print axioms pi_sq_div_sixteen_le_spherePackingDensity4
#print axioms lowerBound_dLOV2014_wanted

end

end MathlibExtTest.Geometry.D4PackingLowerBound
