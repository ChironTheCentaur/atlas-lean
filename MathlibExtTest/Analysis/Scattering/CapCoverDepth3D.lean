/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.CapCoverDepth3D

/-!
# Tests for `CapCoverDepth3D`: non-vacuity, the positive-part control, axiom guards
-/

namespace MathlibExtTest.CapCoverDepth3D

open MathlibExt.Analysis.Scattering.CapCoverDepth3D
open MathlibExt.Analysis.Scattering.TauChartFamily3D (sphereMarg)

/-- **Non-vacuity**: at `d = 1`, `r₀ = 1/4`, `R = 2`, the class `m = (1/4, 1/4, 1/4, 1/2)` contains
the level `1`, and `thr m ≤ 1`. -/
theorem class_instance :
    ∀ i, ![1 / 4, 1 / 4, 1 / 4, 1 / 2] i ≤ sphereMarg 1 (1 / 4) 2 1 i := by
  intro i; fin_cases i <;> simp [sphereMarg] <;> norm_num

theorem thr_instance : thr 1 (1 / 4) ![1 / 4, 1 / 4, 1 / 4, 1 / 2] ≤ 1 :=
  thr_le_of_mem_class one_pos zero_le_one class_instance

/-- The depth is positive at every height, whatever `ρ` is. -/
theorem depth_instance : 0 < depth 1 (1 / 4) 1 2 1 ![1 / 4, 1 / 4, 1 / 4, 1 / 2] (1 / 10) :=
  depth_pos (by norm_num) one_pos _ (by norm_num)

/-- **Control** (REVIEW_CAP_GLUE_SCOPE_SECOND): the positive-part choice `min (η/8) (max ρ 0)` is
`0` at `ρ = 0`, so `depth_pos` would fail for it; the `if` avoids this. -/
theorem posPart_control : min ((1 : ℝ) / 10 / 8) (max 0 0) = 0 := by norm_num

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverDepth3D.depth_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms depth_pos

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverDepth3D.le_sub_depth_of_rho_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms le_sub_depth_of_rho_pos

/--
info: 'MathlibExt.Analysis.Scattering.CapCoverDepth3D.mem_class_R₀_of_rho_nonpos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms mem_class_R₀_of_rho_nonpos

end MathlibExtTest.CapCoverDepth3D
