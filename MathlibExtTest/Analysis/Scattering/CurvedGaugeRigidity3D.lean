/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D.setIntegral_pd_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms setIntegral_pd_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D.gauge_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gauge_identity

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D.exists_gauge_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gauge_bound

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D.exists_gauge_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gauge_stability

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D.exists_gauge_stability_tilt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gauge_stability_tilt

/--
info: 'MathlibExt.Analysis.Scattering.CurvedGaugeRigidity3D.exists_gauge_stability_flat' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_gauge_stability_flat
