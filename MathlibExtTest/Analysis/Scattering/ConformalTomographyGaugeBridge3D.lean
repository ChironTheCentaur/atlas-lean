/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D

/-!
# Axiom Verification for `ConformalTomographyGaugeBridge3D` (AH79B rung 2b)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.ConformalTomographyGaugeBridge3D

open MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D

/-- info: 'MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D.contDiff_fieldOfCovector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_fieldOfCovector

/-- info: 'MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D.isGaugeField_fieldOfCovector' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isGaugeField_fieldOfCovector

/-- info: 'MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D.tensorTomographyPotential_of_conformal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tensorTomographyPotential_of_conformal

/-- info: 'MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D.isAnisoElliptic_confCond' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms isAnisoElliptic_confCond

/-- info: 'MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D.conformal_gauge_mem_ker_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformal_gauge_mem_ker_3D

/-- info: 'MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D.conformal_linearized_kernel_subset_gauge_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms conformal_linearized_kernel_subset_gauge_3D

end MathlibExtTest.Analysis.Scattering.ConformalTomographyGaugeBridge3D
