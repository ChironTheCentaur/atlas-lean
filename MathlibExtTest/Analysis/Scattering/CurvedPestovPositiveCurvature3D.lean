/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovPositiveCurvature3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.setIntegral_weighted_geoX_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_weighted_geoX_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.riccati_absorb' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riccati_absorb

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.riccati_absorb_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms riccati_absorb_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.alphaControlledOn_of_riccati' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alphaControlledOn_of_riccati

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_eq_zero_of_pestov_convex_riccati' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_eq_zero_of_pestov_convex_riccati

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.curvForm_cap_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvForm_cap_eq

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.curvForm_cap_origin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvForm_cap_origin

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.not_curvForm_cap_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms not_curvForm_cap_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.cap_riccati' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_riccati

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.alphaControlledOn_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alphaControlledOn_cap

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.geoX_eq_zero_of_pestov_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_eq_zero_of_pestov_cap

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovTensorTomography3D.cap_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_witness
