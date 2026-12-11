/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingDensityFourDLOVCaps

/-!
# The de Laat–Oliveira–Vallentin bound in dimension four: API checks

The three Bachoc–Vallentin cap certificates have the stated cosines and code sizes, the dLOV shell
caps follow from them, the Wanted `upperBound_dLOV2014_wanted` is proved with the binders of its
statement, and every public theorem uses only the standard axioms (the kernel evaluations of the
certificates add none).
-/

@[expose] public section

set_option linter.style.longLine false

namespace MathlibExtTest.Geometry.SpherePackingDensityFourDLOVCaps

open MathlibExt.Geometry.NearTangencyShells
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.BachocVallentin
open MathlibExt.Geometry.BachocVallentin.PolyCheck
open WantedExt.Geometry.SpherePackingDensityFourDLOVCert
open WantedExt.Geometry.SpherePackingDensityFourDLOVCaps

/-- The certificates: `A(4, 0.508) ≤ 24`, `A(4, 0.517) ≤ 25`, `A(4, 0.525) ≤ 26`. -/
example : BachocVallentinCircleCert ((508 / 1000 : ℚ) : ℝ) 24 := by
  have h := Cap24.circleCert; norm_num at h ⊢; exact h
example : BachocVallentinCircleCert ((517 / 1000 : ℚ) : ℝ) 25 := Cap25.circleCert
example : BachocVallentinCircleCert ((525 / 1000 : ℚ) : ℝ) 26 := by
  have h := Cap26.circleCert; norm_num at h ⊢; exact h

/-- Consumers with the exact binders of the statements. -/
example (i : Fin 3) : SphericalCodeBound4 (1 - 1 / (2 * (1 + dlovε i) ^ 2)) (dlovU i) :=
  sphericalCodeBound4_dlov i
example : spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((130587 : ℝ) / 1000000)) :=
  upperBound_dLOV2014_wanted

/-! ### Axiom audit -/

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Cap24.circleCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cap24.circleCert

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Cap25.circleCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cap25.circleCert

/-- info: 'MathlibExt.Geometry.BachocVallentin.PolyCheck.Cap26.circleCert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cap26.circleCert

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCaps.sphericalCodeBound4_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sphericalCodeBound4_mono

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCaps.sphericalCodeBound4_dlov' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sphericalCodeBound4_dlov

/-- info: 'MathlibExt.Geometry.SpherePackingDensityFourWanted.upperBound_dLOV2014_wanted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_dLOV2014_wanted

end MathlibExtTest.Geometry.SpherePackingDensityFourDLOVCaps
