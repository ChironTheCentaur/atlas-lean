/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND

/-!
# Axiom-Hygiene Tests for `ConformalMetricCurvedSpaceTomographyND`

Verifies that every theorem of Track Q rung Q5 (Laplace–Beltrami operator of `c² g_eucl`,
Liouville gauge to a Schrödinger operator, two-energy and zero-energy recovery of the conformal
factor) depends solely on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND

open MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.pd_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_mul

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.pd_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_sub

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.pd_rpow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_rpow

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.contDiff_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_pd

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.differentiable_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms differentiable_pd

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.contDiff_gaugeFactor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiff_gaugeFactor

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.gaugeFactor_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaugeFactor_pos

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.gaugeFactor_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms gaugeFactor_sq

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.pd_eq_zero_of_eventuallyEq_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms pd_eq_zero_of_eventuallyEq_const

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.sq_mul_pd_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_mul_pd_div

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.liouville_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouville_identity

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.lapBeltrami_eq_expanded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lapBeltrami_eq_expanded

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.lapBeltrami_gauge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lapBeltrami_gauge

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.curvedHelmholtz_iff_schrodinger' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedHelmholtz_iff_schrodinger

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.curvedHelmholtz_iff_schrodinger_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curvedHelmholtz_iff_schrodinger_mul

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.schrodingerPotential_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodingerPotential_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.liouvillePotential_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms liouvillePotential_two

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.schrodingerPotential_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms schrodingerPotential_sub

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.conformalFactor_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalFactor_recovery

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.conformalFactor_unique_two_energies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalFactor_unique_two_energies

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.conformalFactor_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalFactor_stability

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.abs_sqrt_sub_mul_sqrt_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sqrt_sub_mul_sqrt_le

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.conformalFactor_noisy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalFactor_noisy

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.continuous_pd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_pd

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.eq_of_pd_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_pd_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.integral_energy_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_energy_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.conformalFactor_unique_zero_energy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalFactor_unique_zero_energy

/--
info: 'MathlibExt.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND.conformalMetricCurvedSpaceTomography' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms conformalMetricCurvedSpaceTomography

end MathlibExtTest.Analysis.Scattering.ConformalMetricCurvedSpaceTomographyND
