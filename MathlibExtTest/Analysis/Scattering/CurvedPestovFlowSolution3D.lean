/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D
open MathlibExt.Analysis.Scattering.ConformalGeodesicFlow3D
open MathlibExt.Analysis.Scattering

/-- The transport equation for `U f` is unconditional: on the flat metric, for any `C¹` datum. -/
example {R : ℝ} (hR : 0 < R) (T : ℝ) {f : Phase 3 → ℝ} (hf : ContDiff ℝ 1 f) (p : Phase 3) :
    fderiv ℝ (flowIntegral ConformalGeodesicFlow3D.contDiff_zero_fun hR T f) p (cutoffField (fun _ => 0) hR p) =
      f (conformalGeodesicFlow ConformalGeodesicFlow3D.contDiff_zero_fun hR T p) - f p :=
  fderiv_flowIntegral_cutoffField ConformalGeodesicFlow3D.contDiff_zero_fun hR T hf p

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D.fderiv_flowIntegral_cutoffField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fderiv_flowIntegral_cutoffField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D.contDiff_flowIntegral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_flowIntegral

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D.geoX_comp_sphereLift_eq_cutoffField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms geoX_comp_sphereLift_eq_cutoffField

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D.exists_transport_solution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transport_solution

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D.hexit_of_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hexit_of_geometry

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D.hbdry_of_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hbdry_of_geometry

/--
info: 'MathlibExt.Analysis.Scattering.CurvedPestovFlowSolution3D.exists_transport_solution_of_xray' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_transport_solution_of_xray
