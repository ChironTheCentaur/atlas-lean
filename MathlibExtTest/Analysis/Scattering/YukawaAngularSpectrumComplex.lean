/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex

/-!
# Tests for `MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex`

Axiom hygiene checks for the Weyl representation of the Yukawa kernel at complex `α`, `Re α > 0`
(far-to-near-field estimate, step R2b-3).
-/

namespace MathlibExtTest.Analysis.Scattering.YukawaAngularSpectrumComplex

open MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.quadric_mem_slitPlane' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadric_mem_slitPlane

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.rateC_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rateC_sq

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.rateC_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rateC_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.re_rateC_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_rateC_sq

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.decayRatio_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms decayRatio_pos

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.re_rateC_sq_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_rateC_sq_ge

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.re_rateC_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_rateC_ge

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.re_rateC_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_rateC_pos

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.rateC_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rateC_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.differentiableAt_rateC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_rateC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.yukawaC_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawaC_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.angularSpectrumC_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms angularSpectrumC_ofReal

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.norm_yukawaC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_yukawaC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.norm_yukawaC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_yukawaC_le

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.measurable_yukawaC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_yukawaC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.differentiableAt_fourier_yukawaC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_fourier_yukawaC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.differentiableAt_angularSpectrumC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiableAt_angularSpectrumC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.fourier_yukawaC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_yukawaC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.integrable_yukawaC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_yukawaC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.continuous_yukawaC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_yukawaC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.norm_angularSpectrumC_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_angularSpectrumC_le

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.integrable_angularSpectrumC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_angularSpectrumC

/--
info: 'MathlibExt.Analysis.Scattering.YukawaAngularSpectrumComplex.yukawaC_eq_integral_angularSpectrumC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms yukawaC_eq_integral_angularSpectrumC

end MathlibExtTest.Analysis.Scattering.YukawaAngularSpectrumComplex
