/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.ThreePointPackingBound

/-!
# Three-point sphere-packing bound: public API and axiom checks

Checks the Cohn–de Laat–Salmon three-point periodic upper bound, the passage to arbitrary
four-dimensional packings (`spherePackingDensity4_le_of_threePointCert`), and the all-degree
positive-definiteness of the four-dimensional solid Chebyshev-U kernels `solidChebU k`.
-/

@[expose] public section

namespace MathlibExtTest.Geometry.ThreePointPackingBound

open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.ThreePointPackingBound

noncomputable section

example (k : ℕ) : IsPositiveDefiniteKernel (solidChebU k) :=
  isPositiveDefiniteKernel_solidChebU k

example (x : Space) : solidChebU 0 x x = 1 := by simp [solidChebU]

example (k : ℕ) (x : Space) : solidChebU k x x = ((k : ℝ) + 1) * (‖x‖ ^ 2) ^ k :=
  solidChebU_self k x

example {δ : ℝ} (hc : ThreePointCert4 δ) :
    spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * δ) :=
  spherePackingDensity4_le_of_threePointCert hc

/--
info: 'MathlibExt.Geometry.ThreePointPackingBound.isPositiveDefiniteKernel_solidChebU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms isPositiveDefiniteKernel_solidChebU

/--
info: 'MathlibExt.Geometry.ThreePointPackingBound.threePoint_periodic_upperBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms threePoint_periodic_upperBound

/--
info: 'MathlibExt.Geometry.ThreePointPackingBound.spherePackingDensity4_le_of_threePointCert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spherePackingDensity4_le_of_threePointCert

end

end MathlibExtTest.Geometry.ThreePointPackingBound
