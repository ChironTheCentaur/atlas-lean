/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import WantedExt.Geometry.SpherePackingDensityFourDLOVCert

/-!
# The four-dimensional dLOV certificate: API checks

The certificate is the named statement `DLOVCert4` of `SpherePackingDensityFourDLOV` at the
Table 1 shells `(0.008097, 24), (0.017446, 25), (0.025978, 26)` and `δ = 0.130587`, the Wanted
bound `upperBound_dLOV2014` follows from the three caps alone, and every public theorem uses only
the standard axioms (the kernel checks of the certificate add none).
-/

@[expose] public section

namespace MathlibExtTest.Geometry.SpherePackingDensityFourDLOVCert

open WantedExt.Geometry.SpherePackingDensityFourDLOVCert
open WantedExt.Geometry.SpherePackingDensityFourDLOV
open MathlibExt.Geometry.NearTangencyShells
open MathlibExt.Geometry.SpherePackingDensityFourWanted
open scoped SchwartzMap

noncomputable section

/-- The shells and caps are those of dLOV2014 Table 1 (`d = 4`, first three rows). -/
example : dlovε = ![8097 / 1000000, 17446 / 1000000, 25978 / 1000000] := by
  ext i; fin_cases i <;> simp [dlovε, dlovE0, dlovE1, dlovE2]

example : dlovU = ![24, 25, 26] := rfl

/-- The certificate is the named statement, unfolded. -/
example : DLOVCert4 dlovε dlovy dlovU (130587 / 1000000) = ∃ f : 𝓢(Space, ℂ),
    (∀ w : Space, 1 ≤ ‖w‖ →
      (f w).re ≤ ∑ i ∈ Finset.univ.filter (fun i => ‖w‖ < 1 + dlovε i), dlovy i) ∧
    (∀ ξ : Space, 0 ≤ (FourierTransform.fourier (⇑f) ξ).re) ∧
      0 < (FourierTransform.fourier (⇑f) 0).re ∧
        (f 0).re + ∑ i, dlovy i * (dlovU i : ℝ) ≤
          16 * (130587 / 1000000) * (FourierTransform.fourier (⇑f) 0).re := rfl

example : DLOVCert4 dlovε dlovy dlovU (130587 / 1000000) := dlovCert4

example (hcap : ∀ i, NearTangencyCap4 (dlovε i) (dlovU i)) : upperBound_dLOV2014 :=
  upperBound_dLOV2014_of_caps hcap

example (hsc : ∀ i, SphericalCodeBound4 (1 - 1 / (2 * (1 + dlovε i) ^ 2)) (dlovU i)) :
    upperBound_dLOV2014 :=
  upperBound_dLOV2014_of_codes hsc

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.eval_scaleL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_scaleL

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.eval_nonneg_of_intervalCheck'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_nonneg_of_intervalCheck

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.eval_expList_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms eval_expList_le

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.check_Q'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_Q

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.check_P'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_P

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.check_S0'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_S0

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.check_S1'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_S1

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.check_S2'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_S2

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.check_ratio'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms check_ratio

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.dlovP_nonpos'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dlovP_nonpos

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.dlovQ_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dlovQ_nonneg

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.shell_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shell_le

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.dlovy_nonneg'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dlovy_nonneg

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.dlovCert4'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dlovCert4

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.upperBound_dLOV2014_of_caps'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_dLOV2014_of_caps

/-- info: 'WantedExt.Geometry.SpherePackingDensityFourDLOVCert.upperBound_dLOV2014_of_codes'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms upperBound_dLOV2014_of_codes

end

end MathlibExtTest.Geometry.SpherePackingDensityFourDLOVCert
