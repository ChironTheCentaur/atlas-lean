/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.ThinCapAttA3

/-!
# Tests for `MathlibExt.Analysis.Scattering.ThinCapAttA3`

The entries of the identity are `δᵢⱼ` (the diagonal value `WA3`'s amplitudes take), the mean of two
equal sheets is the sheet, and axiom guards on `wa3`, its unconditional form and the pieces.
-/

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D
open MathlibExt.Analysis.Scattering.ThinCapAttA3

/-- The identity's entries are `δᵢⱼ`: off the diagonal `0`. -/
example : entry (ContinuousLinearMap.id ℝ (Vec 2)) 0 1 = 0 := by
  simp [entry, EuclideanSpace.inner_single_left]

/-- On the diagonal `1`. -/
example : entry (ContinuousLinearMap.id ℝ (Vec 2)) 1 1 = 1 := by
  simp [entry]

/-- The mean of two equal sheets is the sheet, entry by entry. -/
example (A : Vec 2 →L[ℝ] Vec 2) (i j : Fin 2) :
    entry ((1 / 2 : ℝ) • (A + A)) i j = entry A i j := by
  rw [entry_half_add]; ring
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA3.wa3' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms wa3
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA3.kernel_merge' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms kernel_merge
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA3.inner_wChord_eq_kernel' depends on axioms:
 [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inner_wChord_eq_kernel
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA3.component_eq_sum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms component_eq_sum
/--
info: 'MathlibExt.Analysis.Scattering.ThinCapAttA3.exists_metric_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms exists_metric_upper
