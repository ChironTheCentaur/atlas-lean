/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PotentialsDensity3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PotentialsDensity3D`
-/

open MathlibExt.Analysis.Scattering.ScatTensorDefs3D
open MathlibExt.Analysis.Scattering.PotentialsDensity3D

/-- A test field is `C¹` with compact support in the region, so the headline applies to it and
its class is the generator of `potSpace` it was built from. -/
example (ch : ScatChart) (F r : ℝ) {w : E3 → Vec3C} (hw : ch.IsTestField w) :
    (memLp_dsF ch F r (hw.1.of_le (by exact_mod_cast le_top)) hw.2.1 hw.2.2).toLp
      (ch.dsF F w) ∈ ch.potSpace F r :=
  dsF_mem_potSpace ch F r (hw.1.of_le (by exact_mod_cast le_top)) hw.2.1 hw.2.2

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsDensity3D.dsF_mem_potSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsF_mem_potSpace

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsDensity3D.dsF_killed'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dsF_killed

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsDensity3D.exists_test_approx'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_test_approx

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsDensity3D.norm_dsF_sub_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_dsF_sub_le
