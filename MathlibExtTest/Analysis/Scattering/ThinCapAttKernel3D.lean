/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapAttKernel3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttKernel3D`

Axiom guards on the chord, kernel and cut lemmas of `WA3`.
-/

open MathlibExt.Analysis.Scattering.ThinCapAttKernel3D
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttKernel3D.wChordIntegral_eq_integral_expMap'
 depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wChordIntegral_eq_integral_expMap
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttKernel3D.inner_vec_eq_kernel' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_vec_eq_kernel
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttKernel3D.kernel_fwdT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_fwdT
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttKernel3D.kernel_bwdT' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kernel_bwdT
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttKernel3D.exists_open_sRatio' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_open_sRatio
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttKernel3D.speed_flow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms speed_flow
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttKernel3D.integrableOn_curvedKernel'
 depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms integrableOn_curvedKernel
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttKernel3D.ampBounds_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ampBounds_mul
