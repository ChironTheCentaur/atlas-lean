/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.LateralSectorCollar3D

/-! Axiom guards for `LateralSectorCollar3D` and `LateralOuterPoincare3D`, and interface checks:
the conclusion is 5d's `LateralSectorCollar K` itself, with no hypothesis. -/

namespace MathlibExtTest.Analysis.Scattering.LateralSectorCollar3D

open MathlibExt.Analysis.Scattering.LocalInjectivity3D
open MathlibExt.Analysis.Scattering.LocalInjectivityStep4_3D
open MathlibExt.Analysis.Scattering.LateralSectorCollar3D

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.lateralSectorCollar' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lateralSectorCollar

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.stepS' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms stepS

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.psi_frame_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psi_frame_le

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.psiBound_small' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms psiBound_small

/--
info: 'MathlibExt.Analysis.Scattering.LateralSectorCollar3D.contDiff_psi' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms contDiff_psi

/--
info: 'MathlibExt.Analysis.Scattering.LateralOuterPoincare3D.outer_poincare_class' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.LateralOuterPoincare3D.outer_poincare_class

/-- The conclusion is 5d's named hypothesis, unchanged, for every chart class. -/
example (K : ChartClass) : LateralSectorCollar K := lateralSectorCollar K

/-- The absorption algebra at concrete numbers: `V = P = Z = 1`, `B = a = 0`, `k = 1`. -/
example : (1 : ENNReal) + 1 ≤ 12 * 1 :=
  absorb_alg (V := 1) (P := 1) (B := 0) (Z := 1) (a := 0) (k := 1) ENNReal.one_ne_top
    (by norm_num) (by simp) (by simp) le_rfl (by simp)

end MathlibExtTest.Analysis.Scattering.LateralSectorCollar3D
