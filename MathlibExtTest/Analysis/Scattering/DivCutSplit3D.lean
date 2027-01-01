/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.DivCutSplit3D

/-!
# Tests for `DivCutSplit3D` (the cut-off split of the frozen divergence on `L²`, 4f C3)
-/

namespace MathlibExtTest.Analysis.Scattering.DivCutSplit3D

open MathlibExt.Analysis.Scattering.DivCutSplit3D
open MathlibExt.Analysis.Scattering.DivL2Extension3D
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (L2S Admissible)
open MathlibExt.Analysis.Scattering.GaugePenaltyLocalization3D (dphi)

/-- Non-vacuity: the cut-off `φ = 1` with zero deviation is a `CutData`. -/
def oneCut : CutData where
  φ := fun _ => 1
  smooth := contDiff_const
  le_one := fun _ => by simp
  G1 := 0
  dphi_le := fun _ _ => by simp [dphi]
  c := fun _ _ _ _ => 0
  d := fun _ _ _ => 0
  hc := fun _ _ _ => contDiff_const
  hd := fun _ _ => continuous_const
  A := 0
  A₁ := 0
  A₂ := 0
  h₀ := fun _ _ _ _ => by simp
  h₁ := fun _ _ _ _ => by simp [dphi]
  h₂ := fun _ _ _ => by simp

/-- An admissible frozen point (`K = 0`, `F = 1`). -/
lemma adm01 : Admissible 0 1 0 0 0 := ⟨le_rfl, by simp, by simp, by simp, by norm_num, one_pos⟩

/-- The operator identity at an admissible point, for `oneCut`. -/
example : (frozenDivL adm01).comp (cutL oneCut.φ oneCut.contDiff1 oneCut.le_one) =
    oneCut.Dop adm01.F_pos 0 0 0 - oneCut.Zop adm01.F_pos - oneCut.Fop adm01.F_pos :=
  frozenDiv_cut_eq adm01 oneCut

/-- The commutator of `φ = 1` vanishes in norm. -/
example (w : L2S) : ‖oneCut.Zop adm01.F_pos w‖ ≤ 0 := by
  have h := norm_Zop_le adm01.F_pos oneCut w
  simpa [oneCut] using h

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.divScatCurvedOp_eq_errOp'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divScatCurvedOp_eq_errOp

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.abs_dFr_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms abs_dFr_le

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.errOp_cut'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms errOp_cut

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.divScatCurvedOp_cut_split'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms divScatCurvedOp_cut_split

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.toHm1_sub'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms toHm1_sub

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.cutLin_smoothC1c'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cutLin_smoothC1c

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.frozenDiv_cut_eq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms frozenDiv_cut_eq

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.norm_frozenDiv_cut_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_frozenDiv_cut_le

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.norm_Zop_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_Zop_le

/--
info: 'MathlibExt.Analysis.Scattering.DivCutSplit3D.solDiv_zero_first'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms solDiv_zero_first

end MathlibExtTest.Analysis.Scattering.DivCutSplit3D
