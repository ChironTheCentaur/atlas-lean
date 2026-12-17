/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D

/-!
# Bukhgeim Stationary Phase in Two Dimensions: API Checks

Verifies the headline theorems of `MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D` and confirms they depend only on the standard Lean
axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.Scattering.BukhgeimStationaryPhase2D

open MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.tendsto_chirpAvg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.tendsto_chirpAvg

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.norm_chirpAvg_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.norm_chirpAvg_le

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.tendsto_stationary_phase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.tendsto_stationary_phase

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.integral_phaseFourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.integral_phaseFourier

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.chirpAvg_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.chirpAvg_eq

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.ae_eq_zero_of_integral_tensor_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.ae_eq_zero_of_integral_tensor_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.integral_mul_bukhgeimMoment' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.integral_mul_bukhgeimMoment

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.ae_eq_zero_of_bukhgeimMoment_isLittleO' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.ae_eq_zero_of_bukhgeimMoment_isLittleO

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.ae_eq_zero_of_bukhgeimMoment_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.ae_eq_zero_of_bukhgeimMoment_eq_zero

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.bukhgeimMoment_eq_neg_remainder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.bukhgeimMoment_eq_neg_remainder

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.bukhgeimProduct_eq_chirp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.bukhgeimProduct_eq_chirp

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.harmonicAt_bukhgeim_holo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.harmonicAt_bukhgeim_holo

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.harmonicAt_bukhgeim_antiholo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.harmonicAt_bukhgeim_antiholo

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.ae_eq_zero_of_bukhgeimProduct_orthogonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.ae_eq_zero_of_bukhgeimProduct_orthogonal

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.IsTest.integrable_fourier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.IsTest.integrable_fourier

/--
info: 'MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.continuous_chirpAvg_uncurry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms MathlibExt.Analysis.Scattering.BukhgeimStationaryPhase2D.continuous_chirpAvg_uncurry

end MathlibExtTest.Analysis.Scattering.BukhgeimStationaryPhase2D

end
