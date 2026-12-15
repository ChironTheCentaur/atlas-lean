/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND

/-!
# Verification Tests for `OpticalTheoremAndReciprocity3DND`

Verifies that all main theorems of Track A Step 48 (exact nonlinear 3D scattering reciprocity,
damped Plancherel energy-dissipation identity, spherical coarea + Lorentzian Ewald-sphere
approximate-identity limit, exact nonlinear 3D Generalized Optical Theorem, Lossless Optical
Theorem, forward-extinction control of total scattering, and non-existence of invisible absorbing
3D scatterers) depend solely on Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

open MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.farFieldAmplitude3D_reciprocity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms farFieldAmplitude3D_reciprocity

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.dampedHelmholtz_energy_dissipation_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz_energy_dissipation_identity

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.integral_R3_eq_spherical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_R3_eq_spherical

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.tendsto_lorentzian_fourier_sq_of_tendsto_L1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_lorentzian_fourier_sq_of_tendsto_L1

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.generalized_optical_theorem_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms generalized_optical_theorem_3D

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.optical_theorem_lossless_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms optical_theorem_lossless_3D

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.forward_extinction_controls_total_scattering_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms forward_extinction_controls_total_scattering_3D

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.no_invisible_absorbing_scatterer_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_invisible_absorbing_scatterer_3D

/--
info: 'MathlibExt.Analysis.Scattering.OpticalTheoremAndReciprocity3DND.no_invisible_passive_absorbing_scatterer_of_ne_zero_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms no_invisible_passive_absorbing_scatterer_of_ne_zero_3D
