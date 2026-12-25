/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.PolarInverse3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.PolarInverse3D

/--
info: 'MathlibExt.Analysis.Scattering.PolarInverse3D.contDiffAt_expJ' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiffAt_expJ

/--
info: 'MathlibExt.Analysis.Scattering.PolarInverse3D.continuousOn_fderiv_expPolar' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms continuousOn_fderiv_expPolar

/--
info: 'MathlibExt.Analysis.Scattering.PolarInverse3D.hasFDerivAt_radialCorrector' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasFDerivAt_radialCorrector

/--
info: 'MathlibExt.Analysis.Scattering.PolarInverse3D.norm_expPolar_sub_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_expPolar_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.PolarInverse3D.polarRadius_le_of_nonTrapping' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarRadius_le_of_nonTrapping

/--
info: 'MathlibExt.Analysis.Scattering.PolarInverse3D.exists_radialCorrectorBound' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_radialCorrectorBound
