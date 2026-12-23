/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D

open MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.continuous_habSym_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habSym_freq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.continuous_habWDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habWDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.continuous_habWX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_habWX

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.norm_habSym_le_any' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habSym_le_any

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.norm_freq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_freq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habWDot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWDot_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habWX_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habWX_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habWMeasure_hasTemperateGrowth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWMeasure_hasTemperateGrowth

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.lintegral_habWMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habWMeasure

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.sq_norm_toLp_habWMeasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_norm_toLp_habWMeasure

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.sq_norm_habEmbedDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_norm_habEmbedDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.sq_norm_habEmbedX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_norm_habEmbedX

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.lintegral_habWMeasure_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_habWMeasure_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habXdot_half_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habXdot_half_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habX_half_lt_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habX_half_lt_top

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habEmbedDot_surj_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habEmbedDot_surj_fourier

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.denseRange_habEmbedDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denseRange_habEmbedDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.denseRange_habEmbedX' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denseRange_habEmbedX

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.memLp_phaseMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_phaseMul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.coeFn_habPhaseMulLin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_habPhaseMulLin

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.norm_habPhaseMulLin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habPhaseMulLin

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habPhaseMulLI_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPhaseMulLI_surjective

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.coeFn_habPhaseMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_habPhaseMul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.measurable_habPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms measurable_habPhase

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.norm_habPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habPhase

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habWDot_mul_conj_habPhase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWDot_mul_conj_habPhase

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.inner_habDeltaInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_habDeltaInv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.norm_comp_linearIsometryEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_comp_linearIsometryEquiv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.norm_habDeltaInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habDeltaInv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.inner_toLp_habDeltaZeta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_toLp_habDeltaZeta

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habDeltaInv_habDeltaZeta' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habDeltaInv_habDeltaZeta

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habTwist_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habTwist_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.inner_habCGOOp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_habCGOOp

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.inner_habCGOSrc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_habCGOSrc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.norm_habCGOSrc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habCGOSrc

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.norm_habCGOOp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habCGOOp_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habCGO_fixed_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGO_fixed_iff

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.exists_habCGO_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habCGO_fixed

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habCGO_fixed_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGO_fixed_unique

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habCGOSrcDot_eq_habDeltaInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGOSrcDot_eq_habDeltaInv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habCGOOpDot_eq_habDeltaInv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGOOpDot_eq_habDeltaInv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.exists_habCGO_fixed_dot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habCGO_fixed_dot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.habEmbedDotL_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habEmbedDotL_apply

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.denseRange_habEmbedDotL' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denseRange_habEmbedDotL

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.exists_habDual_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habDual_ext

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOSpaces3D.exists_habSesq_ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_habSesq_ext
