/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LaunchStayPositive3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.LaunchStayPositive3D`
-/

namespace MathlibExtTest.LaunchStayPositive3D

open MathlibExt.Analysis.Scattering.LaunchStayPositive3D

/-- The frozen parabola of a shallow launch stays positive (`x = 1`, `λ = 1`, `κ = 1`). -/
example (s : ℝ) : 0 < (1 : ℝ) + 1 ^ 2 * (1 * s + (1 - 0 * 1) * s ^ 2) :=
  parabola_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) s

/-- Control: the bend-dip launch really exits (`X(-2) < 0`). -/
example : (7 / 10 : ℝ) + (7 / 10) ^ 2 * (2 * (-2) + (1 - 5 / 7 * (7 / 10)) * (-2) ^ 2) < 0 :=
  exit_of_bend_dip.2.2

/-- info: 'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.taylor_lower' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms taylor_lower

/-- info:
'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.shallow_of_ownBendWeightCut_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms shallow_of_ownBendWeightCut_ne_zero

/-- info: 'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.parabola_pos' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms parabola_pos

/-- info: 'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.stays_pos_of_weight' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stays_pos_of_weight

/-- info: 'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.exit_of_bend_dip' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exit_of_bend_dip

/-- info:
'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.frozen_stays_of_seven_tenths'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms frozen_stays_of_seven_tenths

/-- info: 'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.exit_of_no_cut' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms exit_of_no_cut

/-- info: 'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.taylor_right' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms taylor_right

/-- info: 'MathlibExt.Analysis.Scattering.LaunchStayPositive3D.stays_pos_right' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stays_pos_right

end MathlibExtTest.LaunchStayPositive3D
