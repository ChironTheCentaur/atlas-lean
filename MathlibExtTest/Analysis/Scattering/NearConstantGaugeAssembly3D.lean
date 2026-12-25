/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D

/-!
# Axiom Verification for `NearConstantGaugeAssembly3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.boxSetND_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.boxSetND_mono

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.μBox3_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.μBox3_mono

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrict_μBox3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrict_μBox3

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrLM

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_restrLM_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_restrLM_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrA

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.coeFn_restrA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.coeFn_restrA

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.memLp_indicator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.memLp_indicator

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extLM

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_extLM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_extLM

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extA

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_extA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_extA

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.coeFn_extA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.coeFn_extA

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrA_extA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrA_extA

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrA_embH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrA_embH1

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrA_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrA_mem

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_coe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_embH1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_embH1

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.h1AnisoBilin_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.h1AnisoBilin_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.h1AnisoBilin_restr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.h1AnisoBilin_restr

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity_of_zero_mat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity_of_zero_mat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity_of_grad_zero_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity_of_grad_zero_right

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity_of_grad_zero_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity_of_grad_zero_left

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.contDiff_cubeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.contDiff_cubeCut

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut_nonneg

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cubeCut_le_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.hasCompactSupport_cubeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.hasCompactSupport_cubeCut

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gradVec_cubeCut_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gradVec_cubeCut_eq_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.exists_gradVec_cubeCut_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.exists_gradVec_cubeCut_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.boxSetND_eq_crBoxSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.boxSetND_eq_crBoxSet

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.face_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.face_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.fderiv_re_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.fderiv_re_apply

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.fderiv_ofReal_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.fderiv_ofReal_apply

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_le_sum_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_le_sum_abs

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.exists_smooth_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.exists_smooth_approx

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isClosed_H10_ambient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isClosed_H10_ambient

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extA_mem_H10_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extA_mem_H10_image

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extA_mem_H1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extA_mem_H1

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extH10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extH10

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extH10_coe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extH10_coe

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extH10_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.extH10_mem

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_extH10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_extH10

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.ae_extH10_grad_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.ae_extH10_grad_zero

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.h1AnisoBilin_extH10_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.h1AnisoBilin_extH10_right

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.h1AnisoBilin_extH10_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.h1AnisoBilin_extH10_left

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.oneMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.oneMat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.oneMat_cont' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.oneMat_cont

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isAnisoElliptic_oneMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isAnisoElliptic_oneMat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isAnisoElliptic_oneMat'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isAnisoElliptic_oneMat'

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_restrH1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_restrH1_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.coord_harmonic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.coord_harmonic

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.lt_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.lt_succ

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.corrLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.corrLift

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.corrW' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.corrW

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugePsi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugePsi

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugePsi_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugePsi_mem

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_gaugePsi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.restrH1_gaugePsi

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.ae_gaugePsi_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.ae_gaugePsi_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugePsi_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugePsi_energy

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_gaugePsi_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_gaugePsi_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.fderiv_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.fderiv_eq_zero_of_notMem_tsupport

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gradVec_eq_zero_of_notMem_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gradVec_eq_zero_of_notMem_tsupport

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity_oneMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.bilinDensity_oneMat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.weak_harmonic_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.weak_harmonic_ball

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_sq_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_sq_eq_integral

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integrable_norm_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integrable_norm_sq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integral_ball_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integral_ball_sq_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.interior_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.interior_bound

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.small_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.small_of_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.mSmall_of_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.mSmall_of_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.exists_small_cubeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.exists_small_cubeCut

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cutA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cutA

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cutB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cutB

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cutA_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cutA_pos

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cutA_lt_cutB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.cutA_lt_cutB

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugeCut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugeCut

/-- info: 'MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.shrink' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.shrink

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.exists_gauge_diffeo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.exists_gauge_diffeo

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_lift_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_lift_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.liftConst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.liftConst

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.liftConst_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.liftConst_pos

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gapLe_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gapLe_succ

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.colMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.colMat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.contDiff_colMat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.contDiff_colMat

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integral_push_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integral_push_eq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.srcDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.srcDiv

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.continuous_srcDiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.continuous_srcDiv

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integral_mul_divCol_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integral_mul_divCol_push

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.divCol_push_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.divCol_push_ae

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integral_abs_divCol_push' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.integral_abs_divCol_push

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gradVec_coordFn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gradVec_coordFn

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.divCol_eq_zero_on'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.divCol_eq_zero_on'

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.vanishes_of_tsupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.vanishes_of_tsupport

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.innerCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.innerCube

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isOpen_innerCube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isOpen_innerCube

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.innerCube_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.innerCube_subset

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugeCut_mul_eventuallyEq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gaugeCut_mul_eventuallyEq

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.weak_colMat_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.weak_colMat_inner

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.srcDiv_eq_zero_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.srcDiv_eq_zero_inner

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.outerSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.outerSet

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isOpen_outerSet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isOpen_outerSet

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.notMem_boxSetND_of_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.notMem_boxSetND_of_outer

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_single_eq_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_single_eq_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.abs_srcDiv_le_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.abs_srcDiv_le_outer

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.abs_srcDiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.abs_srcDiv_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isAnisoElliptic_one_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.isAnisoElliptic_one_add

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.divCol_sub_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.divCol_sub_one

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_sum_hatH_push_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_sum_hatH_push_le

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_le_of_mem_boxSetND' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.norm_le_of_mem_boxSetND

/-- info: 'MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gauge_with_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D.gauge_with_error
