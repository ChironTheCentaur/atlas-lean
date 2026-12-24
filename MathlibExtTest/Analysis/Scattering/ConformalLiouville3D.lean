/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ConformalLiouville3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.conformalEnergy_sphereLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalEnergy_sphereLift

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.trace_fderiv_conformalSpray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms trace_fderiv_conformalSpray

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.liouvilleWeight_deriv_add_trace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvilleWeight_deriv_add_trace

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.liouvilleWeight_deriv_add_trace_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvilleWeight_deriv_add_trace_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.hasDerivAt_det_clm_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_det_clm_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.liouvilleWeight_mul_det_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvilleWeight_mul_det_flow

/--
info: 'MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D.liouvillePhase_image_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePhase_image_flow
