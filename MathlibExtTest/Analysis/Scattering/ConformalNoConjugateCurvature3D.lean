/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalNoConjugateCurvature3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.fderiv_conformalSpray_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_conformalSpray_apply

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.hasDerivAt_jacobiNormDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_jacobiNormDeriv

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.jacobi_deriv_zero_of_convex' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms jacobi_deriv_zero_of_convex

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.fderiv_expPolar_injective_of_curvForm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_expPolar_injective_of_curvForm

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.noConjugatePointsOn_of_curvForm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms noConjugatePointsOn_of_curvForm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.gradPart_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gradPart_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.curvForm_nonneg_of_hessPart_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvForm_nonneg_of_hessPart_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.curvForm_nonneg_of_hessian_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvForm_nonneg_of_hessian_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.bowl_curvForm_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bowl_curvForm_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.ConformalNoConjugateSmall3D.bowl_noConjugatePointsOn_of_subset' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bowl_noConjugatePointsOn_of_subset
