/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D

/-!
Axiom audit test twin for `NonlinearMagneticFieldStability3D` (Track D Rung 5:
Tzou 2008 / Sun 1993 / NSU 1995 unconditional explicit `O((log(1/δ))^{-2/15})` `H⁻¹(Q_L)`
logarithmic stability for the full 3D nonlinear magnetic field `curl3D A₁ - curl3D A₂`, with zero
equal-curl hypothesis).
-/

namespace MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D.weakMagSchrod_noisy_general_complex_alessandrini_quasimode_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms weakMagSchrod_noisy_general_complex_alessandrini_quasimode_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D.boxFourier3D_curl3D_bound_of_sun_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxFourier3D_curl3D_bound_of_sun_bound

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D.polarCauchy_cgo_sun_integral_noisy_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms polarCauchy_cgo_sun_integral_noisy_bound

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D.nonlinear_magField_log_stability_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonlinear_magField_log_stability_3D

/--
info: 'MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D.concrete_nonlinear_magField_stability_witness_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_nonlinear_magField_stability_witness_3D

end MathlibExt.Analysis.Scattering.NonlinearMagneticFieldStability3D
