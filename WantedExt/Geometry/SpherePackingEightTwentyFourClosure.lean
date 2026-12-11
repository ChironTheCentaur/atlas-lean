/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingEightTwentyFourUpper
public import WantedExt.Geometry.E8LatticePacking
public import WantedExt.Geometry.LeechLatticePacking

/-!
# Sphere packing in dimensions 8 and 24: the AIM question, proved

The theorem of `SpherePackingEightTwentyFourAIMGeometryProblem280Wanted`, under its original name.
The upper bounds come from the Cohn-Elkies linear programming bound
(`WantedExt.Geometry.SpherePackingEightTwentyFourUpper`), the lower bounds from the `E₈` lattice
packing (`WantedExt.Geometry.E8LatticePacking`) and the Leech lattice packing built from the
binary Golay code (`WantedExt.Geometry.LeechLatticePacking`). It lives downstream of the Wanted
file because those modules import its definitions.
-/

@[expose] public section

namespace MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted

open WantedExt.Geometry.SpherePackingEightTwentyFourUpper

/--
Resolved true: Viazovska proved that no packing of unit balls in `ℝ⁸` is denser than the `E₈`
lattice packing (density `π⁴/384`), and Cohn, Kumar, Miller, Radchenko and Viazovska that the Leech
lattice packing (density `π¹²/12!`) is optimal in `ℝ²⁴`, both with the Cohn-Elkies linear
programming bound. Source: AIM workshop Sphere packings, lattices, groups and infinite dimensional
algebra, problems compiled by L. Carbone, Question 1 (contributed by S. Miller and H. Cohn),
https://aimath.org/WWN/spherepacking/spherepacking.pdf; resolution: M. S. Viazovska, The sphere
packing problem in dimension 8, Ann. of Math. (2) 185 (2017), no. 3, 991-1015, arXiv:1603.04246; H.
Cohn, A. Kumar, S. D. Miller, D. Radchenko and M. Viazovska, The sphere packing problem in dimension
24, Ann. of Math. (2) 185 (2017), no. 3, 1017-1033, arXiv:1603.06518, Viazovska, Theorem 1: no
packing of unit balls in ℝ⁸ has density greater than that of the E₈ lattice packing, Δ₈ = π⁴/384 ≈
0.25367 (introduction), via an optimal Cohn-Elkies function
(https://doi.org/10.4007/annals.2017.185.3.7); Cohn-Kumar-Miller-Radchenko-Viazovska, Theorem 1.1:
the Leech lattice achieves the optimal sphere packing density in ℝ²⁴, namely π¹²/12! =
0.0019295743…, via the linear programming bound, https://doi.org/10.4007/annals.2017.185.3.8.

Proved here: the upper bounds `Δ 8 ≤ π⁴/384` and `Δ 24 ≤ π¹²/12!` by the Cohn-Elkies bound with the
Viazovska and CKMRV magic functions, and the lower bounds by the `E₈` and Leech lattice packings.
-/
theorem spherePackingDensityEightTwentyFour_holds : spherePackingDensityEightTwentyFour :=
  spherePackingDensityEightTwentyFour_of_lowerBounds
    WantedExt.Geometry.E8LatticePacking.pi_pow_four_div_384_le_Δ_eight
    WantedExt.Geometry.LeechLatticePacking.pi_pow_twelve_div_factorial_le_Δ_twentyFour

end MathlibExt.Geometry.SpherePackingEightTwentyFourAIMGeometryProblem280Wanted
