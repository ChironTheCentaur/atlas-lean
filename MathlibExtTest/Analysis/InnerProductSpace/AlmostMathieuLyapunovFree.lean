/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovFree

set_option autoImplicit false

/-!
# Tests for the Lyapunov exponent of the free almost Mathieu cocycle

Axiom checks for the main results of
`MathlibExt.Analysis.InnerProductSpace.AlmostMathieuLyapunovFree`.
-/

@[expose] public section

namespace MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.almostMathieuCocycle_zero_coupling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms almostMathieuCocycle_zero_coupling

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.lyapunovExponent_zero_coupling_neg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_zero_coupling_neg

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.lyapunovExponent_zero_coupling_of_abs_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_zero_coupling_of_abs_le_two

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.lyapunovExponent_zero_coupling_of_two_lt_abs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_zero_coupling_of_two_lt_abs

/--
info: 'MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry.lyapunovExponent_zero_coupling_pos_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lyapunovExponent_zero_coupling_pos_iff

end MathlibExt.Analysis.InnerProductSpace.AlmostMathieuAubry
