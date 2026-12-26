/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.HabermanCGOGap3D

open MathlibExt.Analysis.Scattering.HabermanCGOGap3D

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habShiftDot' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habShiftDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.coeFn_habShiftDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms coeFn_habShiftDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habShiftDot_habEmbedDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habShiftDot_habEmbedDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.norm_habShiftDot_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_habShiftDot_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habGapK' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habGapK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habWDot_tildeFrame₁_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWDot_tildeFrame₁_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habWDot_tildeFrame₂_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habWDot_tildeFrame₂_neg

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habShift₂₁' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habShift₂₁

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habShift₁₂' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habShift₁₂

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habShift₂₁_habEmbedDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habShift₂₁_habEmbedDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habShift₁₂_habEmbedDot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habShift₁₂_habEmbedDot

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.planeWave_habGapK' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms planeWave_habGapK

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.norm_inl_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inl_comp_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.norm_inr_comp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_inr_comp_le

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habermanCGOSolutionsX_of_factors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOSolutionsX_of_factors

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.ae_eq_of_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ae_eq_of_cutoff

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.continuous_planeWave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_planeWave

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.lineDeriv_planeMul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lineDeriv_planeMul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habRealise_shift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habRealise_shift

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habRealise_shift_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habRealise_shift_deriv

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.integrable_of_locInt_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_of_locInt_compact

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habBrownPairX_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBrownPairX_of

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habPotFormC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habPotFormC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habPairIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habPairIntegrandC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairIntegrandC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habPairIntegrandC_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairIntegrandC_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habBrownGapC_eq_integral' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBrownGapC_eq_integral

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habGapC' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habGapC

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habGapC_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habGapC_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habZeta_tilde_add_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habZeta_tilde_add_eq

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habCGOExp_tilde_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGOExp_tilde_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habCGOV_tilde_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGOV_tilde_mul

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habCGODV_tilde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGODV_tilde

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habGapTerm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms habGapTerm

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habPairIntegrandC_tilde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPairIntegrandC_tilde

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.integral_habGapTerm_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_habGapTerm_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.HabCGOSolFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabCGOSolFacts

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.HabCGOWeakSolFacts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabCGOWeakSolFacts

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habLinIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habLinIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habBilIntegrand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habBilIntegrand

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.HabPotIntegralForms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms HabPotIntegralForms

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habGapTerm_lin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGapTerm_lin

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habGapTerm_bil' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habGapTerm_bil

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.integrable_habGapTerm_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_habGapTerm_one

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.integral_habPairIntegrandC_tilde' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integral_habPairIntegrandC_tilde

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habermanCGOSolutionsX_of_forms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOSolutionsX_of_forms

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habCGOWeakSolFacts_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habCGOWeakSolFacts_of

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habermanCGOSolutionsX_of_integralForms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOSolutionsX_of_integralForms

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habPotIntegralForms_of' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habPotIntegralForms_of

/--
info: 'MathlibExt.Analysis.Scattering.HabermanCGOGap3D.habermanCGOSolutionsX_of_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms habermanCGOSolutionsX_of_compact
