/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D

set_option autoImplicit false

open MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.gaugePullback_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaugePullback_comp

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.gaugePullback_inv_cancel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaugePullback_inv_cancel

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.flatTransport_gaugeTransform' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatTransport_gaugeTransform

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.naFlatTransport_globalAnalytic_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naFlatTransport_globalAnalytic_uniqueness

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.naFlatTransport_globalAnalytic_gaugeEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms naFlatTransport_globalAnalytic_gaugeEquiv

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.flatBallQuotient_hasDerivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatBallQuotient_hasDerivAt

/--
info: 'MathlibExt.Analysis.Scattering.NonAbelianGlobalAnalytic3D.flatBallQuotient_eq_one_on_hyperplane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms flatBallQuotient_eq_one_on_hyperplane
