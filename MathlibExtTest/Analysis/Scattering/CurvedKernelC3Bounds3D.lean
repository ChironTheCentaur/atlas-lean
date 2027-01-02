/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CurvedKernelC3Bounds3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.CurvedKernelC3Bounds3D`
-/

namespace MathlibExtTest.CurvedKernelC3Bounds3D

open MathlibExt.Analysis.Scattering.CurvedKernelC3Bounds3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- Control: the identity is its own two-sided inverse. -/
example (a : E3 × E3) : ContDiffAt ℝ 3 (id : E3 × E3 → E3 × E3) a :=
  contDiffAt_of_two_sided_inverse (f := id) contDiffAt_id differentiableAt_id
    (Filter.Eventually.of_forall fun _ => rfl) (Filter.Eventually.of_forall fun _ => rfl)

/-- info:
'MathlibExt.Analysis.Scattering.CurvedKernelC3Bounds3D.contDiffOn_expMap_three'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contDiffOn_expMap_three

/-- info:
'MathlibExt.Analysis.Scattering.CurvedKernelC3Bounds3D.contDiffAt_of_two_sided_inverse'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms contDiffAt_of_two_sided_inverse

/-- info:
'MathlibExt.Analysis.Scattering.CurvedKernelC3Bounds3D.exists_uniform_C3'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exists_uniform_C3

end MathlibExtTest.CurvedKernelC3Bounds3D
