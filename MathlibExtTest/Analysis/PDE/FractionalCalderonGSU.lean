/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.PDE.FractionalCalderonGSU

namespace MathlibExtTest.Analysis.PDE.FractionalCalderonGSU

open MathlibExt.Analysis.PDE.FractionalCalderonGSU

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractionalLaplacianConst_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractionalLaplacianConst_pos

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.balakrishnan_rpow_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms balakrishnan_rpow_integral

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.gagliardo_kernel_heat_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms gagliardo_kernel_heat_integral

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.heat_kernel_fourier_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms heat_kernel_fourier_identity

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_laplacian_symbol_eq_gagliardo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_laplacian_symbol_eq_gagliardo

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.l2_translate_diff_plancherel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms l2_translate_diff_plancherel

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.hs_gagliardo_norm_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hs_gagliardo_norm_eq_fourier

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_poincare_on_Htilde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_poincare_on_Htilde

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fracLaplacian_eq_ext_integral_off_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fracLaplacian_eq_ext_integral_off_support

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.disjoint_support_hs_pairing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms disjoint_support_hs_pairing

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.ext_integral_zero_on_ball_implies_zero_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ext_integral_zero_on_ball_implies_zero_outside

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_laplacian_ucp_L1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_laplacian_ucp_L1

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_laplacian_ucp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_laplacian_ucp

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fracSesqForm_diag_re_ge' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fracSesqForm_diag_re_ge

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_dirichlet_wellposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_dirichlet_wellposed

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_alessandrini_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_alessandrini_identity

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.nonlocal_runge_approximation_density' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms nonlocal_runge_approximation_density

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_calderon_gsu_global_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_calderon_gsu_global_uniqueness

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_calderon_gsu_pointwise_uniqueness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_calderon_gsu_pointwise_uniqueness

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_calderon_monotonicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_calderon_monotonicity

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.poissonSol_restrict_ne_zero_of_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms poissonSol_restrict_ne_zero_of_ne_zero

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_calderon_single_measurement_stability' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_calderon_single_measurement_stability

/-- info: 'MathlibExt.Analysis.PDE.FractionalCalderonGSU.fractional_calderon_gsu_capstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fractional_calderon_gsu_capstone

end MathlibExtTest.Analysis.PDE.FractionalCalderonGSU
