/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND

/-!
# Axiom-Hygiene Tests for `HyperbolicSpacePoincareBallScatteringTomographyND` (Track S, rung S5)

Verifies that every theorem of the Poincaré-ball hyperbolic-space file (Laplace–Beltrami
identification, horospherical eigenfunctions, radial witness, spectral bookkeeping) depends solely
on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND

open MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.quadric_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quadric_line

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.pd_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_pd

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.deriv2_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms deriv2_comp

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hasDerivAt_quadPoly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_quadPoly

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.quotLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quotLine

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.quotDeriv_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms quotDeriv_zero

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.pd_quot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_quot

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.sum_cast_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_cast_two

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.sum_cast_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_cast_one

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.sum_quadratic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sum_quadratic

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.poissonKernel_eq_quadric' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms poissonKernel_eq_quadric

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.norm_sub_sq_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sub_sq_pos

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.poissonKernel_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms poissonKernel_pos

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypLap_comp_poissonKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypLap_comp_poissonKernel

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hasDerivAt_ofReal_cpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_ofReal_cpow

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypLap_poissonKernel_cpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypLap_poissonKernel_cpow

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypLap_horoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypLap_horoWave

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypHelmholtz_horoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypHelmholtz_horoWave

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypLap_poissonKernel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypLap_poissonKernel

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypLap_poissonKernel_harmonic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypLap_poissonKernel_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.norm_horoWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_horoWave

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.horoWave_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms horoWave_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.coshDist_eq_cosh' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms coshDist_eq_cosh

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypLap_coshDist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypLap_coshDist

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypEigenvalue_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypEigenvalue_le

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypEigenvalue_eq_bottom_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypEigenvalue_eq_bottom_iff

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hypEigenvalue_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hypEigenvalue_eq_iff

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.freq_of_hypEigenvalue' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms freq_of_hypEigenvalue

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hasDerivAt_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_line

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.pd_eq_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_eq_fderiv

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.norm_sq_line' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_line

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.natCast_mul_pow_pred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms natCast_mul_pow_pred

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hasDerivAt_pow_mul_inv_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_pow_mul_inv_sq

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hasDerivAt_metricWeight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hasDerivAt_metricWeight

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.differentiable_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms differentiable_pd

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.pd_mul_weight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms pd_mul_weight

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.lapBeltrami_eq_hypLap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms lapBeltrami_eq_hypLap

/-- info: 'MathlibExt.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND.hyperbolicSpacePoincareBallScatteringTomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hyperbolicSpacePoincareBallScatteringTomography

end MathlibExtTest.Analysis.Scattering.HyperbolicSpacePoincareBallScatteringTomographyND
