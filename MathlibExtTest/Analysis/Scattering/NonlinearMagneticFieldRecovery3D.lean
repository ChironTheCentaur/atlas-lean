/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D

/-!
Axiom audit test twin for `NonlinearMagneticFieldRecovery3D` (Track D Rung 4:
Full Sun 1993 / Nakamura–Sun–Uhlmann 1995 nonlinear 3D magnetic field `curl A₁ = curl A₂` and
electric potential `q₁ = q₂` recovery from equal realizable weak `H¹` DtN maps alone, with zero
a priori equal-curl hypothesis).
-/

namespace MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.polarCauchyC_contDiff_and_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarCauchyC_contDiff_and_pde

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.sun_miracle_identity_2D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sun_miracle_identity_2D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.sun_miracle_identity_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sun_miracle_identity_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.curl3D_eq_zero_of_sun_integral_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms curl3D_eq_zero_of_sun_integral_zero

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.polarCauchy3D_contDiff1_fderiv_and_pde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarCauchy3D_contDiff1_fderiv_and_pde

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.polarCauchy3D_contDiff2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarCauchy3D_contDiff2

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.generalPhase_magFaddeevQuasi3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalPhase_magFaddeevQuasi3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.weakMagSchrod_general_complex_alessandrini_quasimode_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakMagSchrod_general_complex_alessandrini_quasimode_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.polarCauchy_cgo_sun_integral_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarCauchy_cgo_sun_integral_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.nonlinear_magField_recovery_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_magField_recovery_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.nonlinear_full_magSchrod_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_full_magSchrod_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D.concrete_nonlinear_magField_and_pot_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_nonlinear_magField_and_pot_witness_3D

end MathlibExt.Analysis.Scattering.NonlinearMagneticFieldRecovery3D
