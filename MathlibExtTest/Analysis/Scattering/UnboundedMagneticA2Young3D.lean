/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false

local notation "R3" => EuclideanSpace ℝ (Fin 3)

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D

/-! Statement freeze and axiom audit for UnboundedMagneticA2Young3D. -/

/-- `young_factor`, as stated. -/
example (k f : ℝ≥0∞) {q r : ℝ} (hq : 0 < q) (hr : 0 < r) (hq3 : q ≤ 3) (hr3 : r ≤ 3) :
    k * f = (k ^ q * f ^ r) ^ (1 / 3 : ℝ) * (k ^ q) ^ (1 / q - 1 / 3) *
      (f ^ r) ^ (1 / r - 1 / 3) := by
  apply young_factor <;> assumption

/-- `lintegral_conv_cube_le`, as stated. -/
example {k f : R3 → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {q r : ℝ} (hq1 : 1 ≤ q) (hr1 : 1 ≤ r) (hq3 : q ≤ 3) (hr3 : r ≤ 3)
    (hqr : 1 / q + 1 / r = 4 / 3) :
    ∫⁻ x, (∫⁻ y, k (x - y) * f y) ^ (3 : ℝ) ≤
      (∫⁻ z, k z ^ q) ^ (3 / q) * (∫⁻ z, f z ^ r) ^ (3 / r) := by
  apply lintegral_conv_cube_le <;> assumption

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D.young_factor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms young_factor

/--
info: 'MathlibExt.Analysis.Scattering.UnboundedMagneticA2Young3D.lintegral_conv_cube_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms lintegral_conv_cube_le

