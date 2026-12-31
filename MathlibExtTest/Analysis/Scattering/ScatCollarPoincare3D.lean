/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

/-! Axiom guards for `ScatCollarPoincare3D`. -/

open MathlibExt.Analysis.Scattering.ScatCollarPoincare3D

/--
info: 'MathlibExt.Analysis.Scattering.ScatCollarPoincare3D.collar_poincare'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collar_poincare

/--
info: 'MathlibExt.Analysis.Scattering.ScatCollarPoincare3D.collar_assembly'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collar_assembly

/--
info: 'MathlibExt.Analysis.Scattering.ScatCollarPoincare3D.cone_l2_two'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cone_l2_two

/--
info: 'MathlibExt.Analysis.Scattering.ScatCollarPoincare3D.level_along_segment'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms level_along_segment

/--
info: 'MathlibExt.Analysis.Scattering.ScatCollarPoincare3D.hasDerivAt_comp_along'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hasDerivAt_comp_along

/--
info: 'MathlibExt.Analysis.Scattering.ScatCollarPoincare3D.collar_poincare_uniform'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms collar_poincare_uniform

/--
info: 'MathlibExt.Analysis.Scattering.ScatCollarPoincare3D.flatCollarGeom_A_nonempty'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms flatCollarGeom_A_nonempty

/--
info: 'MathlibExt.Analysis.Scattering.ScatCollarPoincare3D.killing_control'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms killing_control

/-- The witness meets `collar_poincare`'s geometry with a nonempty collar. -/
example : ∃ G : CollarGeom flatChart 2, G.A.Nonempty := ⟨flatCollarGeom, flatCollarGeom_A_nonempty⟩

/-- The Killing control at `F = L = 1`, for any constant. -/
example (C : ℝ) := killing_control (F := 1) (L := 1) (by norm_num) C
