/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND

/-!
# Axiom Hygiene Tests for `DampedSommerfeldRadiation3DND` (`Step 46`)
-/

open MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND

/--
info: 'MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND.dampedHelmholtz_green3D_away_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz_green3D_away_zero

/--
info: 'MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND.dampedHelmholtz_volumeRaw_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms dampedHelmholtz_volumeRaw_exterior

/--
info: 'MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND.norm_dampedRadialDeriv_sub_alpha_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_dampedRadialDeriv_sub_alpha_le

/--
info: 'MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND.tendsto_damped_sommerfeld_radiation_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_damped_sommerfeld_radiation_3D

/--
info: 'MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND.tendsto_limiting_absorption_exterior_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_limiting_absorption_exterior_3D

/--
info: 'MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND.tendsto_multiAngle_limiting_absorption_exterior_3D' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tendsto_multiAngle_limiting_absorption_exterior_3D

/--
info: 'MathlibExt.Analysis.Scattering.DampedSommerfeldRadiation3DND.multiAngle_absorbing_dampingAnnealing_fullPhysical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms multiAngle_absorbing_dampingAnnealing_fullPhysical
