/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D

/-!
# Axiom Verification for `MollifiedAnisoWeakSol3D` (AH79B rung 3c, part 2)
-/

set_option autoImplicit false

namespace MathlibExtTest.Analysis.Scattering.MollifiedAnisoWeakSol3D

open MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.mollify_ofReal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mollify_ofReal

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.contDiff_rmoll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_rmoll

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.fderiv_rmoll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_rmoll

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.memLp_rmoll_and_integral_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms memLp_rmoll_and_integral_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.integral_sq_rmoll_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_sq_rmoll_le

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.tendsto_integral_sq_rmoll_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tendsto_integral_sq_rmoll_sub

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.fderiv_rmoll_eq_rmoll' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fderiv_rmoll_eq_rmoll

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.div_mollFlux_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms div_mollFlux_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.anisoOp_apply_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms anisoOp_apply_coord

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.contDiff_mollRem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms contDiff_mollRem

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.weak_eq_mollRem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms weak_eq_mollRem

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.abs_tcomm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms abs_tcomm_eq

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.tcomm_L2_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tcomm_L2_bound

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.commVec_coord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms commVec_coord

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.norm_sq_commVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms norm_sq_commVec_le

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.integral_sq_commVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms integral_sq_commVec_le

/-- info: 'MathlibExt.Analysis.Scattering.MollifiedAnisoWeakSol3D.mollified_caccioppoli_h2' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms mollified_caccioppoli_h2

end MathlibExtTest.Analysis.Scattering.MollifiedAnisoWeakSol3D
