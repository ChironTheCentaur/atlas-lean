/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals

/-!
# Tests for `MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals`

Axiom hygiene checks for the Cauchy–Schlömilch Laplace integrals (far-to-near-field estimate,
step R2b-1).
-/

namespace MathlibExtTest.Analysis.Scattering.SubordinationLaplaceIntegrals

open MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals

/--
info: 'MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals.integral_Ioi_comp_div' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioi_comp_div

/--
info: 'MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals.integrableOn_Ioi_comp_div_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrableOn_Ioi_comp_div_iff

/--
info: 'MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals.cauchySchlomilch_gaussian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cauchySchlomilch_gaussian

/--
info: 'MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals.integral_Ioi_exp_neg_div_sub_mul_div_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioi_exp_neg_div_sub_mul_div_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.SubordinationLaplaceIntegrals.integral_Ioi_exp_neg_div_sub_mul_div_mul_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_Ioi_exp_neg_div_sub_mul_div_mul_sqrt

end MathlibExtTest.Analysis.Scattering.SubordinationLaplaceIntegrals
