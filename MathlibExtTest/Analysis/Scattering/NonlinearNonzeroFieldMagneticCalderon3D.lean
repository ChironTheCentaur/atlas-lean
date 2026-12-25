/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D

/-!
Axiom audit test twin for `NonlinearNonzeroFieldMagneticCalderon3D` (Track D Rung 3:
Sun 1993 / Nakamura–Sun–Uhlmann 1995 nonlinear 3D magnetic Schrödinger Calderón uniqueness and
unconditional `O((log(1/δ))^{-2/7})` logarithmic stability at genuinely nonzero magnetic field
`B = curl A₁ = curl A₂ ≠ 0`).
-/

namespace MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.norm_magTransportCoeff_add_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_magTransportCoeff_add_le

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.magSchrodOpC_cgo_exp_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magSchrodOpC_cgo_exp_phase

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.exists_magFaddeev_fixedPoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_magFaddeev_fixedPoint

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.magFaddeevQuasi3D_uniform_H1_and_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms magFaddeevQuasi3D_uniform_H1_and_residual

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.nonlinear_nonzeroField_magSchrod_fourier_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_nonzeroField_magSchrod_fourier_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.nonlinear_nonzeroField_magSchrod_uniqueness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_nonzeroField_magSchrod_uniqueness_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.nonlinear_nonzeroField_magSchrod_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_nonzeroField_magSchrod_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.hasMagFourierBound_of_contDiff_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasMagFourierBound_of_contDiff_compact

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D.concrete_nonzeroField_nonlinear_magSchrod_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_nonzeroField_nonlinear_magSchrod_witness_3D

end MathlibExt.Analysis.Scattering.NonlinearNonzeroFieldMagneticCalderon3D
