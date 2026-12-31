/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.WeakGradExtend3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.WeakGradExtend3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.WeakGradExtend3D

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradExtend3D.exists_cutoff_one_near'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGradExtend3D.exists_cutoff_one_near

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradExtend3D.HasWeakGradOn.of_vanish_off'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGradExtend3D.HasWeakGradOn.of_vanish_off

/--
info: 'MathlibExt.Analysis.Scattering.WeakGradExtend3D.HasWeakGradOn.ae_zero_of_ae_zero'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.WeakGradExtend3D.HasWeakGradOn.ae_zero_of_ae_zero

end MathlibExtTest.Analysis.Scattering.WeakGradExtend3D
