/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.tensorStabilityEstimate_of_curvForm_nonpos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tensorStabilityEstimate_of_curvForm_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.gaugeStabilityEstimate_of_tensor' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gaugeStabilityEstimate_of_tensor

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.exists_gauge_holder_of_gauge_stability' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_holder_of_gauge_stability

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.exists_gauge_holder_of_tensor_stability' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_holder_of_tensor_stability

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.tensorStabilityEstimate_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms tensorStabilityEstimate_tilt

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.exists_gauge_holder_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_gauge_holder_tilt

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.curvForm_tilt_e0_e1' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvForm_tilt_e0_e1

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.curvForm_tilt_e1_e2' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms curvForm_tilt_e1_e2

/--
info: 'MathlibExt.Analysis.Scattering.GeneralBackgroundStability3D.not_constantCurvature_tilt' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_constantCurvature_tilt
