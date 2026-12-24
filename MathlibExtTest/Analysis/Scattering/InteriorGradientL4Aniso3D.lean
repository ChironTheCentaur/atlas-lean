/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D

/-!
# Axiom Verification for `InteriorGradientL4Aniso3D` (AH79B rung 3c, part 3)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.InteriorGradientL4Aniso3D

open MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D.norm_gradient_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_gradient_eq

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D.eLpNorm_two_eq_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_two_eq_sqrt

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D.integral_norm_sq_fderiv_cutoff_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_norm_sq_fderiv_cutoff_le

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D.exists_seq_tendsto_ae_rmoll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms exists_seq_tendsto_ae_rmoll

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D.eLpNorm_six_cutoff_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_six_cutoff_mul_le

/-- info: 'MathlibExt.Analysis.Scattering.InteriorGradientL4Aniso3D.eLpNorm_four_restrict_le_of_cutoff_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms eLpNorm_four_restrict_le_of_cutoff_eq_one

end MathlibExtTest.Analysis.Scattering.InteriorGradientL4Aniso3D
