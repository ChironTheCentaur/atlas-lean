/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellConvexExtension3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellConvexExtension3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.ShellConvexExtension3D

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtension3D.metric_chrBil'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtension3D.metric_chrBil

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtension3D.exists_dual'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtension3D.exists_dual

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtension3D.inner_chrBil_conf'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtension3D.inner_chrBil_conf

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtension3D.fderiv_conf_apply'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtension3D.fderiv_conf_apply

end MathlibExtTest.Analysis.Scattering.ShellConvexExtension3D
