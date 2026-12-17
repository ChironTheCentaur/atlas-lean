/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D`

Axiom hygiene checks: every theorem depends only on the standard axioms.
-/

namespace MathlibExtTest.Analysis.Scattering.FaddeevLatticeSum3D

open MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.faddeevEigG_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevEigG_re

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.sum_sq_inner_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_inner_re

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.sq_sum3_mul_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sq_sum3_mul_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.sum_sq_shiftedFreq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_sq_shiftedFreq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.latticeWeight_le_eight_sq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms latticeWeight_le_eight_sq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.sum_latticeWeight_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms sum_latticeWeight_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.quarter_le_shiftedRadSq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms quarter_le_shiftedRadSq

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.inv_sq_shiftedRadSq_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_sq_shiftedRadSq_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.inv_normSq_le_of_re' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_normSq_le_of_re

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.inv_normSq_le_of_im' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_normSq_le_of_im

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.half_le_add_two_mul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms half_le_add_two_mul

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.faddeevEigG_re'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms faddeevEigG_re'

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.inv_normSq_faddeevEigG_le_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_normSq_faddeevEigG_le_far

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.abs_le_of_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms abs_le_of_near

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.inv_normSq_faddeevEigG_le_near' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_normSq_faddeevEigG_le_near

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.inv_normSq_faddeevEigG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inv_normSq_faddeevEigG_le

/--
info: 'MathlibExt.Analysis.Scattering.FaddeevLatticeSum3D.summable_and_tsum_inv_normSq_faddeevEigG_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms summable_and_tsum_inv_normSq_faddeevEigG_le

end MathlibExtTest.Analysis.Scattering.FaddeevLatticeSum3D
