/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.PolarBoxOne3D

namespace MathlibExtTest.Analysis.Scattering.PolarBoxOne3D

open MathlibExt.Analysis.Scattering.PolarBoxOne3D

/-- Non-vacuity: the inner bump of a unit box is `1` at the centre. -/
example : phi0 (L := 1) one_pos 0 = 1 :=
  MathlibExt.Analysis.Scattering.BendPositivity3D.bumpBox_eq_one _ _ fun i => by
    simp

/-- Non-vacuity: the outer bump vanishes outside the box (at `Z = 2 e₀`, `L = 1`). -/
example : psi0 (L := 1) one_pos (EuclideanSpace.single 0 2) = 0 := by
  by_contra h
  have := MathlibExt.Analysis.Scattering.BendPositivity3D.mem_boxSet_of_bumpBox_ne _ _ h 0
  simp at this

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxOne3D.polarBoxData_of_place' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polarBoxData_of_place

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxOne3D.phi0_mul_psi0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms phi0_mul_psi0

/-- H2 non-vacuity: at `λ_w = 1`, `l₂ = 0` the unit is `1/8`, below `λ_w/(3(1+l₂)) = 1/3`. -/
example : famUnit 1 0 = 1 / 8 := by norm_num [famUnit]

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxOne3D.famUnit_le_lat' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms famUnit_le_lat

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxOne3D.famUnit_extent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms famUnit_extent

end MathlibExtTest.Analysis.Scattering.PolarBoxOne3D
