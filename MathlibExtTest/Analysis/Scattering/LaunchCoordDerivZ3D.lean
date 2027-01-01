/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D`
-/

namespace MathlibExtTest.LaunchCoordDerivZ3D

open MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D.box_launch_lam_fderivZ_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms box_launch_lam_fderivZ_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D.norm_boxUZ'_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_boxUZ'_le

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D.diag_facts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms diag_facts

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCoordDerivZ3D.norm_frozenVZ'_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms norm_frozenVZ'_le

/-- The diagonal embedding doubles its argument. -/
example (k : EuclideanSpace ℝ (Fin 3)) : dg k = (k, k) := rfl

end MathlibExtTest.LaunchCoordDerivZ3D
