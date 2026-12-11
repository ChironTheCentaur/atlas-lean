/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingDensityFourDLOVCert
public import MathlibExt.Geometry.Spherical.BachocVallentinFour
public import MathlibExt.Geometry.Spherical.BachocVallentinCap24
public import MathlibExt.Geometry.Spherical.BachocVallentinCap25
public import MathlibExt.Geometry.Spherical.BachocVallentinCap26

/-!
# The de Laat–Oliveira–Vallentin bound `δ₄ ≤ 0.130587`, unconditional

Source: D. de Laat, F. M. de Oliveira Filho and F. Vallentin, *Upper bounds for packings of
spheres of several radii*, Forum of Mathematics, Sigma 2 (2014), arXiv:1206.2608, Theorem 1.4 and
Table 1; the caps come from C. Bachoc and F. Vallentin, *New upper bounds for kissing numbers
from semidefinite programming*, J. Amer. Math. Soc. 21 (2008).

`upperBound_dLOV2014_of_codes` needs, for the three shells `εᵢ = 0.008097, 0.017446, 0.025978`,
the spherical-code bounds `A(4, 1 − 1/(2(1+εᵢ)²)) ≤ 24, 25, 26`. Each follows from a
Bachoc–Vallentin certificate at a slightly larger cosine `s = 0.508, 0.517, 0.525`
(`BachocVallentinCap24/25/26`, checked by kernel evaluation), since a bound at a larger cosine
is a bound at every smaller one (`sphericalCodeBound4_mono`). The Wanted
`upperBound_dLOV2014_wanted` is proved here under its original name; it lives downstream of the
Wanted file because the certificates import its definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Geometry.SpherePackingDensityFourDLOVCaps

open MathlibExt.Geometry.NearTangencyShells
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open WantedExt.Geometry.SpherePackingDensityFourDLOVCert
open MathlibExt.Geometry.BachocVallentin.PolyCheck

/-- A spherical-code bound at cosine `s` holds at every smaller cosine. -/
theorem sphericalCodeBound4_mono {s s' : ℝ} {U : ℕ} (h : SphericalCodeBound4 s U) (hs : s' ≤ s) :
    SphericalCodeBound4 s' U :=
  fun S hS hp => h S hS (hp.mono' fun _ _ hxy => hxy.trans hs)

/-- `A(4, 1 − 1/(2(1+εᵢ)²)) ≤ Uᵢ` for the three dLOV shells. -/
theorem sphericalCodeBound4_dlov (i : Fin 3) :
    SphericalCodeBound4 (1 - 1 / (2 * (1 + dlovε i) ^ 2)) (dlovU i) := by
  fin_cases i
  · refine sphericalCodeBound4_mono (sphericalCodeBound4_of_circleCert Cap24.circleCert) ?_
    simp [dlovε, dlovE0]; norm_num
  · refine sphericalCodeBound4_mono (sphericalCodeBound4_of_circleCert Cap25.circleCert) ?_
    simp [dlovε, dlovE1]; norm_num
  · refine sphericalCodeBound4_mono (sphericalCodeBound4_of_circleCert Cap26.circleCert) ?_
    simp [dlovε, dlovE2]; norm_num

end WantedExt.Geometry.SpherePackingDensityFourDLOVCaps

namespace MathlibExt.Geometry.SpherePackingDensityFourWanted

/-- **de Laat–Oliveira–Vallentin upper bound for sphere packing in dimension four.** The sphere
packing density $\Delta_4$ of $\mathbb{R}^4$, the supremum of the upper densities of all packings
of congruent balls in $\mathbb{R}^4$, satisfies
$\Delta_4 \le \frac{\pi^2}{2} \cdot \frac{130587}{1000000}$.

Source: dLOV2014 Table 1. Proved from the exact certificate `DLOVCert4` and the three
Bachoc–Vallentin cap certificates (`BachocVallentinCap24/25/26`, checked by kernel evaluation). -/
theorem upperBound_dLOV2014_wanted : upperBound_dLOV2014 :=
  WantedExt.Geometry.SpherePackingDensityFourDLOVCert.upperBound_dLOV2014_of_codes
    WantedExt.Geometry.SpherePackingDensityFourDLOVCaps.sphericalCodeBound4_dlov

end MathlibExt.Geometry.SpherePackingDensityFourWanted
