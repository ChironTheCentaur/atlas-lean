/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.IsotropicSmallCube3D

/-!
# Axiom Verification for `IsotropicSmallCube3D`
-/

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.divAnisoOpR_iso' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.divAnisoOpR_iso

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.laplace_of_divAnisoOpR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.laplace_of_divAnisoOpR

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.exists_smooth_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.exists_smooth_solution

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.exists_three_solutions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.exists_three_solutions

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.exists_local_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.exists_local_coordinates

/-- info: 'MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.local_uniqueness_small_cube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.IsotropicSmallCube3D.local_uniqueness_small_cube
