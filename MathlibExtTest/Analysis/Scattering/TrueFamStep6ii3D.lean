/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TrueFamStep6ii3D

/-! Axiom guards for `TrueFamStep6ii3D`: a smooth compactly supported field whose ray transform
along a kept launch of the true family `fam40` is not zero. -/

namespace MathlibExtTest.Analysis.Scattering.TrueFamStep6ii3D

open MathlibExt.Analysis.Scattering
open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.TrueFamWitnessFamily3D
open MathlibExt.Analysis.Scattering.TrueFamStep6ii3D
open scoped ContDiff

/--
info: 'MathlibExt.Analysis.Scattering.TrueFamStep6ii3D.rayI_fbump_ne' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rayI_fbump_ne

/-- The field is smooth, compactly supported, the family is true, and the ray transform is
nonzero (`rayI` carries no `χ`; the launch has `lam = 0`). -/
example : ContDiff ℝ ∞ fbump ∧ HasCompactSupport fbump ∧
    TrueFam TensorChartClassWitness3D.K₁' fam40 ∧
    rayI fam40 fbump TrueFamNoGoWitness3D.z₀ 0 0 ≠ 0 :=
  ⟨contDiff_fbump, hasCompactSupport_fbump, trueFam_fam40, rayI_fbump_ne⟩

end MathlibExtTest.Analysis.Scattering.TrueFamStep6ii3D
