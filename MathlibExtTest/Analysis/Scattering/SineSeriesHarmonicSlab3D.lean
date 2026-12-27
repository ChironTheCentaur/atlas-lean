/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D

/-!
# Axiom Verification for `SineSeriesHarmonicSlab3D` (`AH65-A`)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.SineSeriesHarmonicSlab3D

open MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D

/-- info: 'MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D.sine_series_1D_vanish_of_interval' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sine_series_1D_vanish_of_interval

/-- info: 'MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D.sine_series_2D_vanish_of_rect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms sine_series_2D_vanish_of_rect

/-- info: 'MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D.ae_eq_const_of_integral_mul_deriv_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ae_eq_const_of_integral_mul_deriv_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D.slab_harmonic_front_series_rep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms slab_harmonic_front_series_rep

/-- info: 'MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D.front_slab_vanish_of_patch_normal_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms front_slab_vanish_of_patch_normal_zero

/-- info: 'MathlibExt.Analysis.Scattering.SineSeriesHarmonicSlab3D.front_slab_vanish_of_subbox_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms front_slab_vanish_of_subbox_zero

end MathlibExtTest.Analysis.Scattering.SineSeriesHarmonicSlab3D
