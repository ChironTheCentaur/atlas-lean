/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D

/-!
# Axiom Verification for `IsotropicBackgroundExample3D` (AH79B rung 5)
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.ser_dq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.ser_dq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.wn_dq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.wn_dq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.contDiff_prof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.contDiff_prof

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.hasFDerivAt_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.hasFDerivAt_lin

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.fderiv_prof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.fderiv_prof

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.laplace_prof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.laplace_prof

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.exists_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.exists_freq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.isAnisoElliptic_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.isAnisoElliptic_sq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.exists_lipschitz_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.exists_lipschitz_sq

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.exists_nonconstant_background' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.exists_nonconstant_background

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.exists_nonconstant_smallFourierDefect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.IsotropicBackgroundExample3D.exists_nonconstant_smallFourierDefect
