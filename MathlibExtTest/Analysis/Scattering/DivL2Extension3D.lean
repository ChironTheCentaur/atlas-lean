/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DivL2Extension3D

/-!
# Tests for `DivL2Extension3D` (the weighted divergence on `L²` fields, tensor rigidity 4f)
-/

namespace MathlibExtTest.Analysis.Scattering.DivL2Extension3D

open MathlibExt.Analysis.Scattering.DivL2Extension3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (L2S)

/-- Non-vacuity: a constant-coefficient first-order operator (`c = d = 1`) extends to `L²`
with the stated bound, at `F = 1`. -/
example (w : L2S) :
    ‖errOpL (c := fun _ _ _ _ => 1) (d := fun _ _ _ => 1) (A := 1) (A₁ := 0) (A₂ := 1)
      one_pos (fun _ _ _ => contDiff_const) (fun _ _ => continuous_const)
      (fun _ _ _ _ => by simp) (fun _ _ _ _ => by
        simp [MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D.dphi])
      (fun _ _ _ => by simp) w‖ ≤ √(errConst 1 1 0 1) * ‖w‖ :=
  norm_errOpL_le _ _ _ _ _ _ w

/-- The `H-first` constant is `√3 · max (15 A) (15 A₁ + 4 A₂)`. -/
example : firstConst 1 0 0 = √3 * 15 := by simp [firstConst]

/-- `δ_j`'s `Hm1F` norm is `√divNegSq` on every `L²` field, at an admissible point. -/
example (w : L2S) : ‖frozenDivL (K := 0) (F := 1) (a₁ := 0) (a₂ := 0) (b := 0)
    ⟨le_rfl, by simp, by simp, by simp, by norm_num, one_pos⟩ w‖ =
      √(MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D.divNegSq 1 0 0 0 w) :=
  norm_frozenDivL _ w

/-- `C¹_c` is dense in `L²`. -/
example : DenseRange toL2 := denseRange_toL2

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.norm_sq_toHm1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sq_toHm1

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.denseRange_toL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms denseRange_toL2

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.norm_errOpL_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_errOpL_le

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.norm_sq_errOpL_toL2' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_sq_errOpL_toL2

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.hFirst_of_errOpL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hFirst_of_errOpL

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.hZero_of_errOpL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hZero_of_errOpL

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.div_of_split' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_of_split

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.le_of_le_on_C1c' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms le_of_le_on_C1c

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.hm1BoxSq_deltaBox' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms hm1BoxSq_deltaBox

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.norm_frozenDivL' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_frozenDivL

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.frozenDivL_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenDivL_smooth

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.eq_of_eq_on_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_eq_on_smooth

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.norm_cutL_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_cutL_le

/--
info: 'MathlibExt.Analysis.Scattering.DivL2Extension3D.div_of_split_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms div_of_split_smooth

end MathlibExtTest.Analysis.Scattering.DivL2Extension3D
