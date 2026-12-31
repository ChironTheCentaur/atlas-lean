/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.CollarSlabPoincare3D

/-! Axiom guards for `CollarSlabPoincare3D`. -/

namespace MathlibExtTest.Analysis.Scattering.CollarSlabPoincare3D

open MathlibExt.Analysis.Scattering.CollarSlabPoincare3D

/--
info: 'MathlibExt.Analysis.Scattering.CollarSlabPoincare3D.re_integral_conj_frame_w' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms re_integral_conj_frame_w

/--
info: 'MathlibExt.Analysis.Scattering.CollarSlabPoincare3D.step_zero_w' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_zero_w

/--
info: 'MathlibExt.Analysis.Scattering.CollarSlabPoincare3D.step_i_w' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms step_i_w

/--
info: 'MathlibExt.Analysis.Scattering.CollarSlabPoincare3D.scat_poincare_w' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_poincare_w

/--
info: 'MathlibExt.Analysis.Scattering.CollarSlabPoincare3D.scat_poincare_w_graph' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms scat_poincare_w_graph

/--
info: 'MathlibExt.Analysis.Scattering.CollarSlabPoincare3D.slabWeight_slabW' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slabWeight_slabW

/--
info: 'MathlibExt.Analysis.Scattering.CollarSlabPoincare3D.slab_poincare_graph' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms slab_poincare_graph

end MathlibExtTest.Analysis.Scattering.CollarSlabPoincare3D
