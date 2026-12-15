/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D

/-!
# Stochastic random-medium tomography (3D): axiom audit

Confirms that every theorem of `MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D`
depends only on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.StochasticRandomMediumTomography3D

open MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.continuous_subBornClamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_subBornClamp

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_subBornClamp_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_subBornClamp_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.subBornClamp_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms subBornClamp_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.bornBiasConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms bornBiasConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_lt_one_of_subBorn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_lt_one_of_subBorn

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_forwardMap_sub_firstBorn_le_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_forwardMap_sub_firstBorn_le_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_firstBorn_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_firstBorn_le'

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_forwardMap_le_of_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_forwardMap_le_of_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.continuousOn_forwardMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuousOn_forwardMap

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.continuous_forwardMap_comp_clamp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_forwardMap_comp_clamp

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.aestronglyMeasurable_forwardMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_forwardMap_comp

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.integrable_norm_pow_of_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_norm_pow_of_bound

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.integrable_forwardMap_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_forwardMap_comp

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.randomMedium_mean_bias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms randomMedium_mean_bias

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.randomMedium_mean_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms randomMedium_mean_recovery

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.abs_sq_norm_sub_sq_norm_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_sq_norm_sub_sq_norm_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_mul_conj_sub_mul_conj_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_mul_conj_sub_mul_conj_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.channel_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms channel_bounds

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.abs_powerSpectrum_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_powerSpectrum_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_covariance_sub_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_covariance_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.aestronglyMeasurable_channel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms aestronglyMeasurable_channel

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_channel_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_channel_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.randomMedium_powerSpectrum_bias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms randomMedium_powerSpectrum_bias

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.randomMedium_covariance_bias' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms randomMedium_covariance_bias

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.empirical_mean_concentration' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms empirical_mean_concentration

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.empirical_mean_concentration_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms empirical_mean_concentration_sqrt

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.randomMedium_empirical_powerSpectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms randomMedium_empirical_powerSpectrum

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.helmholtzNeumannConst_nonneg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtzNeumannConst_nonneg

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.helmholtz3D_subBorn_consts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_subBorn_consts

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.helmholtz3D_randomMedium_mean_recovery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_randomMedium_mean_recovery

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.spectralProj_compl_empty_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms spectralProj_compl_empty_apply

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.memLp_farFieldTestFun' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms memLp_farFieldTestFun

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.inner_farFieldTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_farFieldTest

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.norm_farFieldTest_sq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_farFieldTest_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.helmholtz3D_randomMedium_powerSpectrum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_randomMedium_powerSpectrum

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.exists_supportedL2_norm_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_supportedL2_norm_eq

/--
info: 'MathlibExt.Analysis.Scattering.StochasticRandomMediumTomography3D.helmholtz3D_randomMedium_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms helmholtz3D_randomMedium_witness

end MathlibExtTest.Analysis.Scattering.StochasticRandomMediumTomography3D
