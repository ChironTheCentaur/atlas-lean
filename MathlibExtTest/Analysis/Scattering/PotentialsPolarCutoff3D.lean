/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D`
-/

open MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D

/-- The step is `0` up to `1` and `1` from `2` on. -/
example : β 1 = 0 ∧ β 2 = 1 := ⟨β_eq_zero le_rfl, β_eq_one le_rfl⟩

/-- On the witness chart, the frame derivative of `x` along `V₀` is `x²`. -/
example (w : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.E3) :
    fderiv ℝ (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.xc 1 1 (1 / 10)) w
      (MathlibExt.Analysis.Scattering.PolarCapScatChart3D.witnessChart.frame w 0) =
      MathlibExt.Analysis.Scattering.PolarCapScatChart3D.xc 1 1 (1 / 10) w ^ 2 :=
  fderiv_xc_frame w 0

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D.fderiv_xc_frame'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fderiv_xc_frame

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D.exists_bound_closed'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_bound_closed

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D.polar_sigma2_mem_potSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_sigma2_mem_potSpace

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D.polar_dsF_mem_potSpace'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_dsF_mem_potSpace

/--
info: 'MathlibExt.Analysis.Scattering.PotentialsPolarCutoff3D.polar_dsF_killed'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms polar_dsF_killed
