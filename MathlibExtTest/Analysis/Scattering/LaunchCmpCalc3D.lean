/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchCmpCalc3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchCmpCalc3D`
-/

namespace MathlibExtTest.LaunchCmpCalc3D

open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCmpCalc3D.Cmp.mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmp.mul

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCmpCalc3D.Cmp.comp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmp.comp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCmpCalc3D.Cmp.exp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmp.exp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchCmpCalc3D.Cmp.inv'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Cmp.inv

/-- A constant compares with itself at zero cost. -/
example (c : ℝ) : Cmp (fun _ : ℝ => c) (fun _ => c) 0 0 (0 : ℝ) 0 0 |c| 0 := Cmp.const c 0

end MathlibExtTest.LaunchCmpCalc3D
