/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D
import MathlibExt.Analysis.Scattering.ScatStarOpIMS3D
import MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D
import MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D
import MathlibExt.Analysis.Scattering.NormalUpperBound3D

/-!
# Tests for the 4f-A assembly (`ScatStarOpAssembly3D`, `ScatStarOpIMS3D`, `ScatFrozenStarL2_3D`)
-/

open MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D

/-- The threshold is explicit: with `C_* = 1`, `M = 1` and the three local constants `1`, `C_o = 0`,
`R₀ = 4 · (2 · 3) + 1 = 25`. -/
example : absorbR0 1 1 1 1 1 0 = 25 := by
  unfold absorbR0; norm_num

/-- `NormalFreeze` is satisfiable (zero freezing error). -/
example {ι : Type*} (s : Finset ι) (C R : ℝ) (x N : ι → ℝ) (hC : 0 ≤ C) (hR : 0 < R)
    (hx : ∀ j ∈ s, 0 ≤ x j) : NormalFreeze s C R x N (fun _ => 0) := by
  intro j hj
  have := hx j hj
  have : 0 ≤ C / R + C * x j * R := by positivity
  positivity

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absorb_core

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.star_op_assembly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms star_op_assembly

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.star_op_assembly_delta' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms star_op_assembly_delta

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_fails_without_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absorb_fails_without_comm

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_fails_below_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absorb_fails_below_threshold

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpIMS3D.ims_pointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatStarOpIMS3D.ims_pointwise

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpIMS3D.ims_integral_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatStarOpIMS3D.ims_integral_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D.frozenStarL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D.frozenStarL2

/--
info: 'MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D.frozenFullH1SqL2_toLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D.frozenFullH1SqL2_toLp

/--
info: 'MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D.hfroz_shape' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatFrozenStarL2_3D.hfroz_shape

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpIMS3D.ims_integral_le_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatStarOpIMS3D.ims_integral_le_sub

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D.inv_jw_cube_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D.inv_jw_cube_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D.inv_jw_cube_linear_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D.inv_jw_cube_linear_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D.lintegral_weighted_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatBoxQuantChange3D.lintegral_weighted_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_core_sol' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_core_sol

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_core_sol_solenoidal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_core_sol_solenoidal

/--
info: 'MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_sol_fails_without_div' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ScatStarOpAssembly3D.absorb_sol_fails_without_div

/--
info: 'MathlibExt.Analysis.Scattering.NormalUpperBound3D.normal_upper_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalUpperBound3D.normal_upper_core

/--
info: 'MathlibExt.Analysis.Scattering.NormalUpperBound3D.normal_upper_assembly' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalUpperBound3D.normal_upper_assembly

/--
info: 'MathlibExt.Analysis.Scattering.NormalUpperBound3D.normal_upper_fails_without_far' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.NormalUpperBound3D.normal_upper_fails_without_far
