/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.PolarBoxClass3D

/-!
# Tests for `PolarBoxClass3D` (tensor rigidity 4f, C2 close)
-/

namespace MathlibExtTest.Analysis.Scattering.PolarBoxClass3D

open MathlibExt.Analysis.Scattering.PolarBoxDeviation3D

/-- The tangential vector has no normal component and the given tangential ones. -/
example : tanVec 2 3 0 = 0 ∧ tanVec 2 3 1 = 2 ∧ tanVec 2 3 2 = 3 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [tanVec_apply]

/-- The planar triangle inequality, on the extreme case. -/
example : √(3 ^ 2 + 4 ^ 2 : ℝ) ≤ √(3 ^ 2 + 0 ^ 2) + √(0 ^ 2 + 4 ^ 2) := by
  simpa using sqrt_add_sq_le (3 : ℝ) 0 0 4


/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.xc_polarBox_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms xc_polarBox_bounds

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.ynorm_polarBox_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ynorm_polarBox_le

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.chr_box_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms chr_box_class

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData.ofPointwise' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.ofPointwise

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.bendForm_centre_eq_hess' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bendForm_centre_eq_hess

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.bendForm_centre_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bendForm_centre_le

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData.bend_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.bend_le

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.PolarBoxData.h1LocErr_of_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms PolarBoxData.h1LocErr_of_lower

end MathlibExtTest.Analysis.Scattering.PolarBoxClass3D
