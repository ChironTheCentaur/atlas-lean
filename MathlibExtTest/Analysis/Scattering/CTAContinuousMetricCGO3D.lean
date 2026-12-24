/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D

set_option autoImplicit false

/-! # Tests for `CTAContinuousMetricCGO3D`

Axiom guards for the main results.
-/

/--
info: 'MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D.weighted_ibp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D.weighted_ibp

/--
info: 'MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D.carleman_c2c_est' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D.carleman_c2c_est

/--
info: 'MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D.carleman_c2c_potential_est' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D.carleman_c2c_potential_est

/--
info: 'MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D.exists_cgo_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.CTAContinuousMetricCGO3D.exists_cgo_remainder
