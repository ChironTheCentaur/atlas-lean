/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LateralCoverClass3D

/-! Axiom guards for `LateralCoverClass3D`. -/

namespace MathlibExtTest.Analysis.Scattering.LateralCoverClass3D

open MathlibExt.Analysis.Scattering.LateralCoverClass3D

/--
info: 'MathlibExt.Analysis.Scattering.LateralCoverClass3D.ac_spec_of' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ac_spec_of

/--
info: 'MathlibExt.Analysis.Scattering.LateralCoverClass3D.ac_spec' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ac_spec

/--
info: 'MathlibExt.Analysis.Scattering.LateralCoverClass3D.leading_order_ac_fails' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms leading_order_ac_fails

/--
info: 'MathlibExt.Analysis.Scattering.LateralCoverClass3D.Yc_sq_ge' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Yc_sq_ge

/--
info: 'MathlibExt.Analysis.Scattering.LateralCoverClass3D.sqrt_two_mul_lt_of' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sqrt_two_mul_lt_of

/--
info: 'MathlibExt.Analysis.Scattering.LateralCoverClass3D.ηLat_pos' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ηLat_pos

/--
info: 'MathlibExt.Analysis.Scattering.LateralCoverClass3D.lateralCover_class' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lateralCover_class

/--
info: 'MathlibExt.Analysis.Scattering.LateralCoverClass3D.lateralCover_mem' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lateralCover_mem

end MathlibExtTest.Analysis.Scattering.LateralCoverClass3D
