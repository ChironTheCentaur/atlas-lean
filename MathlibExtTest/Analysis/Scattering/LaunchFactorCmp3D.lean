/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchFactorCmp3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchFactorCmp3D`
-/

namespace MathlibExtTest.LaunchFactorCmp3D

open MathlibExt.Analysis.Scattering.LaunchFactorCmp3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorCmp3D.cmp_cylS'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_cylS

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorCmp3D.cmp_cylL'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_cylL

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorCmp3D.cmp_dir'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_dir

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorCmp3D.hasDerivAt_expMom'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms hasDerivAt_expMom

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorCmp3D.cmp_expMom'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cmp_expMom

/-- info:
'MathlibExt.Analysis.Scattering.LaunchFactorCmp3D.launchMoment_eq_expMom'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms launchMoment_eq_expMom

/-- The moment at `u = 0` is the weight's integral. -/
example (S : ℝ) (w a : ℝ → ℝ) : expMom S w a 0 = ∫ l in (-S)..S, w l := by simp [expMom]

end MathlibExtTest.LaunchFactorCmp3D
