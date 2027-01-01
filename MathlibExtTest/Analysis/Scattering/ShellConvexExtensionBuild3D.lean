/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D`

Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.ShellConvexExtensionBuild3D

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.sphereForm_radialConf'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.sphereForm_radialConf

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.contDiff_blendC'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.contDiff_blendC

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.exists_bound_bilin'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.exists_bound_bilin

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.exists_convex_extension'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.exists_convex_extension

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.sphereForm_full_of_tangent'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.sphereForm_full_of_tangent

/--
info: 'MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.exists_convex_extension_full'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.ShellConvexExtensionBuild3D.exists_convex_extension_full

end MathlibExtTest.Analysis.Scattering.ShellConvexExtensionBuild3D
