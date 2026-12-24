/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D

/-!
# Axiom-Guard Tests for `MatchedSpaceMandache3D` (AH5)

Verifies that every headline theorem in `MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D`
depends strictly on the standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.fourier_iterDirDerivR' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.fourier_iterDirDerivR

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.hasSobolevBound_of_mem_smoothClass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.hasSobolevBound_of_mem_smoothClass

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.smoothClass_subset_inSobolevClass3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.smoothClass_subset_inSobolevClass3D

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.norm_contrastExt_toLp_eq_norm_toL2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.norm_contrastExt_toLp_eq_norm_toL2

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_mandache_lower_bound_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_mandache_lower_bound_3D

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_two_sided_log_bracket_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_two_sided_log_bracket_3D

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_caps_two_sided_log_bracket_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_caps_two_sided_log_bracket_3D

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_no_holder_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_no_holder_3D

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_no_holder_reconstruction_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_no_holder_reconstruction_3D

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.ceiling_sub_eps_le_rateExponent_gammaForEps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.ceiling_sub_eps_le_rateExponent_gammaForEps

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_exponent_bracket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_sobolev_exponent_bracket

/--
info: 'MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_space_mandache_3D_closed_form_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms
  MathlibExt.Analysis.Scattering.MatchedSpaceMandache3D.matched_space_mandache_3D_closed_form_capstone
