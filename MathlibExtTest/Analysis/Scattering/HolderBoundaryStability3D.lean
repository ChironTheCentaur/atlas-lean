/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HolderBoundaryStability3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.HolderBoundaryStability3D

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStability3D.exists_holder_of_gauge_defect_hyp' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_holder_of_gauge_defect_hyp

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStability3D.rayTensor_eq_integral' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayTensor_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStability3D.integrable_tensorQuad_flow' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrable_tensorQuad_flow

/--
info: 'MathlibExt.Analysis.Scattering.HolderBoundaryStability3D.abs_integral_tensorQuad_le' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_integral_tensorQuad_le
