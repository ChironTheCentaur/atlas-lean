/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND

/-!
# Axiom-Hygiene Tests for `PhotoacousticKirchhoffPressureND`

Verifies that every declaration of the photoacoustic Kirchhoff-pressure module depends solely on
`[propext, Classical.choice, Quot.sound]`.
-/

namespace MathlibExtTest.Analysis.Scattering.PhotoacousticKirchhoffPressureND

open MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.kirchhoffPressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoffPressure

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.integrable_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms integrable_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.sphereMean_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMean_sub

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.hasDerivAt_sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.hasDerivAt_mul_sphereMean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasDerivAt_mul_sphereMean

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.kirchhoffPressure_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms kirchhoffPressure_sub

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.sphereMean_eq_zero_of_kirchhoffPressure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMean_eq_zero_of_kirchhoffPressure

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.eq_of_kirchhoffPressure_frontier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_kirchhoffPressure_frontier

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.sphereMean_eq_zero_of_large' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sphereMean_eq_zero_of_large

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.eq_of_kirchhoffPressure_sphere' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms eq_of_kirchhoffPressure_sphere

/--
info: 'MathlibExt.Analysis.Scattering.PhotoacousticKirchhoffPressureND.photoacoustic_pressure_uniqueness_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms photoacoustic_pressure_uniqueness_three

end MathlibExtTest.Analysis.Scattering.PhotoacousticKirchhoffPressureND
