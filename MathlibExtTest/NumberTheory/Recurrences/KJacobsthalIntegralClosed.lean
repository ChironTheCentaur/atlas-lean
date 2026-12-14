/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.KJacobsthalIntegralClosed

namespace MetaMathlibExt

/--
info: 'MetaMathlibExt.kJacobsthal_binet_identities' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kJacobsthal_binet_identities

/--
info: 'MetaMathlibExt.kJacobsthal_add_formulas' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms kJacobsthal_add_formulas

/--
info: 'MetaMathlibExt.lucasU_kJacobsthal_mul_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lucasU_kJacobsthal_mul_eq_integral

/--
info: 'MetaMathlibExt.lucasU_kJacobsthal_even_odd_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lucasU_kJacobsthal_even_odd_eq_integral

/--
info: 'MetaMathlibExt.lucasV_kJacobsthal_mul_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lucasV_kJacobsthal_mul_eq_integral

/--
info: 'MetaMathlibExt.lucasV_kJacobsthal_even_odd_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms lucasV_kJacobsthal_even_odd_eq_integral

/--
info: 'MetaMathlibExt.jacobsthal_mul_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms jacobsthal_mul_eq_integral

/--
info: 'MetaMathlibExt.jacobsthal_even_odd_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms jacobsthal_even_odd_eq_integral

/--
info: 'MetaMathlibExt.jacobsthalLucas_mul_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms jacobsthalLucas_mul_eq_integral

/--
info: 'MetaMathlibExt.jacobsthalLucas_mul_add_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms jacobsthalLucas_mul_add_eq_integral

end MetaMathlibExt
