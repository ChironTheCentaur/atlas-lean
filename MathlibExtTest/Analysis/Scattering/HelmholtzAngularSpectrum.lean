/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum

/-!
# Tests for `MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum`

Axiom hygiene checks for the Weyl representation of the outgoing Helmholtz kernel by limiting
absorption (far-to-near-field estimate, step R2b-4).
-/

namespace MathlibExtTest.Analysis.Scattering.HelmholtzAngularSpectrum

open MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.rate0_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate0_re

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.rate0_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate0_im

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.rate0_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate0_sq

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.norm_rate0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rate0

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.rate0_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rate0_ne_zero

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.norm_sub_sq_le_of_quarter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_sub_sq_le_of_quarter

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.quadric_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadric_im

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.quadric_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quadric_re

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.rateC_re_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rateC_re_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.rateC_im_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms rateC_im_nonpos

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.norm_rateC_sub_rate0_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rateC_sub_rate0_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.tendsto_rateC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_rateC

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.abs_le_norm_quadric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_le_norm_quadric

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.norm_rateC_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_rateC_ge

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.re_rateC_ge_rate0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms re_rateC_ge_rate0

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.norm_angularSpectrumC_le_helmholtzBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_angularSpectrumC_le_helmholtzBound

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.norm_angularSpectrum0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_angularSpectrum0

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.ae_ne_ewald' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_ne_ewald

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.measurable_helmholtzBoundRadial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_helmholtzBoundRadial

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.integrableOn_singular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_singular

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.integrableOn_radial' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_radial

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.integrable_helmholtzBound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_helmholtzBound

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.integrable_angularSpectrum0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_angularSpectrum0

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.tendsto_angularSpectrumC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_angularSpectrumC

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.tendsto_yukawaC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_yukawaC

/--
info: 'MathlibExt.Analysis.Scattering.HelmholtzAngularSpectrum.helmholtzKernel_eq_integral_angularSpectrum0' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzKernel_eq_integral_angularSpectrum0

end MathlibExtTest.Analysis.Scattering.HelmholtzAngularSpectrum
