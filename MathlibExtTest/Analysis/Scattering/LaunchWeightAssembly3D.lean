/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D`
-/

namespace MathlibExtTest.LaunchWeightAssembly3D

open MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D.cmp_bend'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_bend

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D.rel_ownBendWeight'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_ownBendWeight

/-- info:
'MathlibExt.Analysis.Scattering.LaunchWeightAssembly3D.rel_conj'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rel_conj

/-- `W′` at `κ = 1`, `μ = 0` is half the moment. -/
example (F S : ℝ) (χ : ℝ → ℝ) :
    MathlibExt.Analysis.Scattering.KernelToBox3D.ownBendWeight F S χ 1 0 =
      MathlibExt.Analysis.Scattering.LaunchFactorCmp3D.expMom S (fun l => χ l ^ 2)
        (fun l => F * l ^ 2 / 2) 1 * (1 / 2) := by
  rw [ownBendWeight_eq]; simp

end MathlibExtTest.LaunchWeightAssembly3D
