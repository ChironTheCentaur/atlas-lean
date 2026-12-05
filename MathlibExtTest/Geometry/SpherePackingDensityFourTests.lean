/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingPeriodicApprox
public import MathlibExt.Geometry.SpherePackingD4Cert
public import WantedExt.Geometry.SpherePackingDensityFourWanted

/-!
# Verification tests for 4D sphere packing bounds and periodic approximation
-/

@[expose] public section

open MathlibExt.Geometry.SpherePackingDensityFourWanted
open MathlibExt.Geometry.SpherePackingPeriodicApprox
open MathlibExt.Geometry.SpherePackingD4Cert

namespace MathlibExtTest.Geometry.SpherePackingDensityFourTests

example : ENNReal.ofReal (Real.pi ^ 2 / 16) ≤ spherePackingDensity4 :=
  lowerBound_dLOV2014_wanted

example : ∀ ε : ℝ, 0 < ε → ∃ P : Packing,
    P.IsPeriodic ∧ spherePackingDensity4 ≤ upperDensity P + ENNReal.ofReal ε :=
  periodicApproximation_wanted

example : spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13126 : ℝ) / 100000)) :=
  upperBound_CE2003_new_wanted

example : spherePackingDensity4 ≤ ENNReal.ofReal ((Real.pi ^ 2 / 2) * ((13127 : ℝ) / 100000)) :=
  upperBound_CE2003_Rogers_wanted

example : centerDensity4 ≤ ENNReal.ofReal ((13126 : ℝ) / 100000) :=
  (centerDensity_upper_iff ((13126 : ℝ) / 100000) (by norm_num)).2 upperBound_CE2003_new_wanted

#print axioms lowerBound_dLOV2014_proved
#print axioms periodicApproximation_proved
#print axioms spherePackingDensity4_le_of_cohnElkies
#print axioms fourier_d4Witness
#print axioms eval_d4QInt_nonneg
#print axioms eval_d4PInt_nonpos
#print axioms upperBound_CE2003_new_proved
#print axioms upperBound_CE2003_Rogers_proved
#print axioms lowerBound_dLOV2014_wanted
#print axioms periodicApproximation_wanted
#print axioms upperBound_CE2003_new_wanted
#print axioms upperBound_CE2003_Rogers_wanted

end MathlibExtTest.Geometry.SpherePackingDensityFourTests
