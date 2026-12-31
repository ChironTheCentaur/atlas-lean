/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeightedBoxFactor3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeightedBoxFactor3D`
-/

namespace MathlibExtTest.WeightedBoxFactor3D

open MathlibExt.Analysis.Scattering.WeightedBoxFactor3D

/-- The algebra `E_w = m E + δw (K̂ + E)` on constants: `1 · 3 + 1 · (2 + 3) = 8`. -/
example (p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) :
    weightedRem (fun _ => 1) (fun _ => 1) (fun _ => 2) (fun _ => 3) p = 8 := by
  norm_num [weightedRem]

/-- info:
'MathlibExt.Analysis.Scattering.WeightedBoxFactor3D.weightedRem_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weightedRem_bounds

/-- info:
'MathlibExt.Analysis.Scattering.WeightedBoxFactor3D.hasFDerivAt_weightedRem'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasFDerivAt_weightedRem

/-- info:
'MathlibExt.Analysis.Scattering.WeightedBoxFactor3D.weightedRem_m_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms weightedRem_m_zero

end MathlibExtTest.WeightedBoxFactor3D
