/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchRelCalc3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchRelCalc3D`
-/

namespace MathlibExtTest.LaunchRelCalc3D

open MathlibExt.Analysis.Scattering.LaunchRelCalc3D
open MathlibExt.Analysis.Scattering.LaunchCmpCalc3D (Cmp)

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRelCalc3D.Rel.of_cmp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.of_cmp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRelCalc3D.Rel.mul'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.mul

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRelCalc3D.Rel.add'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.add

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRelCalc3D.Rel.exp'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.exp

/-- info:
'MathlibExt.Analysis.Scattering.LaunchRelCalc3D.Rel.mono'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms Rel.mono

/-- A constant pair is relative-exact against `|c| + 1`. -/
example (c : ℝ) : Rel (fun _ : ℝ => c) (fun _ => c) 0 0 (0 : ℝ) (|c| + 0 + 1) 0 0 (0 + 0) :=
  Rel.of_cmp (Cmp.const c 0)

end MathlibExtTest.LaunchRelCalc3D
