/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D

/-!
# Tests for `FrozenKernelSymbolL2_3D` (4f-C: kernel = symbol on `L²`, frozen-kernel tail N4)
-/

open MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)

namespace MathlibExtTest.Analysis.Scattering.FrozenKernelSymbolL2_3D

/-- Control: the separation hypothesis of the tail is not vacuous. The cut-off `0` vanishes within
any distance of any set (so `tail_cexp` applies to it), while a cut-off that is `1` at a point of
`B` is NOT allowed (`vanish_of_sep` cannot hold at `x = y ∈ B`). -/
example (B : Set E3) (R : ℝ) : ∀ x y, y ∈ B → ‖x - y‖ < R → (fun _ : E3 => (0 : ℝ)) x = 0 :=
  fun _ _ _ _ => rfl

example (y : E3) (R : ℝ) (hR : 0 < R) :
    ¬ ∀ x z, z ∈ ({y} : Set E3) → ‖x - z‖ < R → (fun _ : E3 => (1 : ℝ)) x = 0 := by
  intro h
  have := h y y rfl (by simpa using hR)
  norm_num at this

/-- Control: the profile comparison needs `‖z‖ ≥ R`; at `z = 0` (`‖z‖ = 0 < R = 1`) the half-rate
exponential `e^{-c R/2}` is `< 1 = e^{0}`, so the bound cannot hold without separation. -/
example : Real.exp (-(1 * 1) / 2) < 1 := by
  calc Real.exp (-(1 * 1) / 2) < Real.exp 0 := Real.exp_lt_exp.2 (by norm_num)
    _ = 1 := Real.exp_zero

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.coeFn_finsetSum' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.coeFn_finsetSum

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.frozenKernel_op_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.frozenKernel_op_congr

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fourier_corrKer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fourier_corrKer

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.frozenKernel_op_eq_entryOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.frozenKernel_op_eq_entryOp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fourier_entryOp_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fourier_entryOp_ae

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fourier_normalOpL2_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fourier_normalOpL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fourier_fullOpL2_ae' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fourier_fullOpL2_ae

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.frozenFullH1SqL2_eq_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.frozenFullH1SqL2_eq_kernel

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.hfroz_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.hfroz_kernel

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.decayProf_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.decayProf_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.tail_cexp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.tail_cexp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.tail_op_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.tail_op_eq

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.h1_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.h1_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.h1_sum_cexp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.h1_sum_cexp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fullOp_tail_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.fullOp_tail_le

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.pair_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.pair_bounds

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.pair_bounds_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.pair_bounds_comp

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.vanish_of_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.vanish_of_sep

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.sum_cexp_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.sum_cexp_weak

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.sum_cexp_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.sum_cexp_norm

/--
info: 'MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.h1_sum_scalar' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.FrozenKernelSymbolL2_3D.h1_sum_scalar

end MathlibExtTest.Analysis.Scattering.FrozenKernelSymbolL2_3D
