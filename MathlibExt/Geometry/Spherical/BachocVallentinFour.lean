/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.NearTangencyShells
public import MathlibExt.Geometry.Spherical.BachocVallentinCircle

/-!
# Bachoc–Vallentin certificates and the dLOV near-tangency caps in `ℝ⁴`

`SphericalCodeBound4 s U` (from `MathlibExt.Geometry.NearTangencyShells`) is
`BachocVallentin.SphericalCodeBound Space s U`, so a Bachoc–Vallentin certificate proves it
(`sphericalCodeBound4_of_bachocVallentinCert`), and with it the near-tangency cap
`NearTangencyCap4 ε U` used by de Laat–Oliveira–Vallentin Theorem 1.4
(`nearTangencyCap4_of_circleCert`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Geometry.NearTangencyShells

open MathlibExt.Geometry.BachocVallentin
open MathlibExt.Geometry.SpherePackingDensityFourWanted

/-- `ℝ⁴` has dimension `4`. -/
theorem finrank_space : Module.finrank ℝ Space = 4 := finrank_euclideanSpace_fin

/-- **`A(4, s) ≤ U` from a Bachoc–Vallentin certificate.** -/
theorem sphericalCodeBound4_of_bachocVallentinCert {s : ℝ} {U : ℕ}
    (h : BachocVallentinCert Space s U) : SphericalCodeBound4 s U :=
  sphericalCodeBound_of_bachocVallentinCert h

/-- **`A(4, s) ≤ U` from a circle certificate.** -/
theorem sphericalCodeBound4_of_circleCert {s : ℝ} {U : ℕ} (h : BachocVallentinCircleCert s U) :
    SphericalCodeBound4 s U :=
  sphericalCodeBound_of_circleCert finrank_space h

/-- **The dLOV near-tangency cap from a circle certificate** at `s = 1 − 1/(2(1+ε)²)`. -/
theorem nearTangencyCap4_of_circleCert {ε : ℝ} {U : ℕ} (hε : 0 ≤ ε) (hφ : (1 + ε) ^ 2 ≤ 2 + ε)
    (h : BachocVallentinCircleCert (1 - 1 / (2 * (1 + ε) ^ 2)) U) : NearTangencyCap4 ε U :=
  nearTangencyCap4_of_sphericalCode hε hφ (sphericalCodeBound4_of_circleCert h)

end MathlibExt.Geometry.NearTangencyShells
