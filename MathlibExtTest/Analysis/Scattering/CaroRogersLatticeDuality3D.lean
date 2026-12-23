/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D

open MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.exists_bound_torusToBoxND_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_bound_torusToBoxND_cell

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.memLp_torus_cell_tau' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_torus_cell_tau

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.coeFn_crCellLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_crCellLp

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.repr_crCellLp_eq_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms repr_crCellLp_eq_cell

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.closedBall_subset_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms closedBall_subset_cell

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.repr_crCellLp_eq_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms repr_crCellLp_eq_fourier

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crCellLp_eq_indicator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crCellLp_eq_indicator

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.inner_crCellLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_crCellLp

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.inner_repr_crCellLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_repr_crCellLp

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.fourier_lineDeriv_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_lineDeriv_apply

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.inner_ej' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_ej

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.fourier_crZetaOp_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms fourier_crZetaOp_apply

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.vanish_off_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms vanish_off_cell

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crCoef_schwartz_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crCoef_schwartz_apply

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crCoef_lineDeriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crCoef_lineDeriv

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crCoef_crZetaOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crCoef_crZetaOp

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crZetaSym_crLatZeta_lattice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crZetaSym_crLatZeta_lattice

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.inner_eq_inner_of_pointwise' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_eq_inner_of_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.memℓp_weight_crCoef' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memℓp_weight_crCoef

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crCellVec_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crCellVec_apply

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.continuous_crFrameField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_crFrameField

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.continuous_crFieldSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_crFieldSq

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crMulAbOp_crCellLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crMulAbOp_crCellLp

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crMulA2Op_crCellLp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crMulA2Op_crCellLp

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.inner_crCellVec_crSchrodingerOp3D_cell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_crCellVec_crSchrodingerOp3D_cell

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.lineDeriv_ej_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineDeriv_ej_eq_sum

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.inner_crCellVec_crSchrodingerOp3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_crCellVec_crSchrodingerOp3D

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.smul_tauFreqVec3D_eq_crLatPt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms smul_tauFreqVec3D_eq_crLatPt

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crXWeight_moderate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crXWeight_moderate

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crSampConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crSampConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.crCutConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms crCutConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.norm_crCellVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_crCellVec_le

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.norm_le_of_ae_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_le_of_ae_pullback

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.boxSetND_b3_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms boxSetND_b3_eq

/--
info: 'MathlibExt.Analysis.Scattering.CaroRogersLatticeDuality3D.norm_cubeVec_sub_crCellVec_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_cubeVec_sub_crCellVec_le
