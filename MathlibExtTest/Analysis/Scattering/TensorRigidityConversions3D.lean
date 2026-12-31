/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorRigidityConversions3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TensorRigidityConversions3D`
-/

open MeasureTheory Metric Real SchwartzMap LineDeriv MathlibExt.Analysis.Scattering.FreezingMultiplierCZ3D
  MathlibExt.Analysis.Scattering.TensorRigidityConversions3D
open scoped ComplexInnerProductSpace

local notation "E3" => EuclideanSpace ℝ (Fin 3)

local notation "L2" => Lp (α := E3) ℂ 2

/-- `h1Ball_reOp` / `h1Ball_imOp` give `hKr` / `hKi` of `freezing_assembly_entries`, in its exact
shape, from complex entry operators with #1692's bounds. -/
example {L κ : ℝ} (T : Fin 6 → Fin 6 → L2 → L2) (hT0 : ∀ a a' u, ‖T a a' u‖ ≤ κ * ‖u‖)
    (hTW : ∀ a a' u (v : E3) (ψ : 𝓢(E3, ℂ)),
      ‖⟪(∂_{v} ψ).toLp 2, T a a' u⟫‖ ≤ κ * ‖v‖ * ‖u‖ * ‖ψ.toLp 2‖) :
    (∀ a a' (w : E3 → ℝ), MemLp w 2 →
      H1Ball L (κ * √(∫ x, w x ^ 2)) (κ * √(∫ x, w x ^ 2)) (reOp (T a a') w)) ∧
    (∀ a a' (w : E3 → ℝ), MemLp w 2 →
      H1Ball L (κ * √(∫ x, w x ^ 2)) (κ * √(∫ x, w x ^ 2)) (imOp (T a a') w)) :=
  ⟨fun a a' => h1Ball_reOp (hT0 a a') (hTW a a'), fun a a' => h1Ball_imOp (hT0 a a') (hTW a a')⟩

/-- The two weight conversions chain: for `F ≥ 1`, `1 + π²|ν|² ≤ F² + 4π²|ν|² ≤ max(F², 4)(1 + π²|ν|²)`. -/
example {F : ℝ} (hF : 1 ≤ F) (ν : E3) :
    1 + π ^ 2 * ‖ν‖ ^ 2 ≤ weightF F ν ∧ weightF F ν ≤ max (F ^ 2) 4 * (1 + π ^ 2 * ‖ν‖ ^ 2) := by
  have h1 := halfWeight_one_sq_le_weightF hF ν
  have h2 := weightF_le_max_mul F ν
  rw [halfWeight_one_sq] at h1 h2
  exact ⟨h1, h2⟩

/-- The partition step with the trivial partition `φ = 1`. -/
example {h : E3 → ℝ} (hint : Integrable h) :
    ∫ z, h z = ∑ j ∈ ({0} : Finset ℕ), ∫ z, (fun (_ : ℕ) (_ : E3) => (1 : ℝ)) j z ^ 2 * h z :=
  integral_eq_sum_pou {0} _ (fun _ _ => by simp) fun _ _ => by simpa using hint

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.weightF_le_max_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.weightF_le_max_mul

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.halfWeight_one_sq_le_weightF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.halfWeight_one_sq_le_weightF

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.sum_sq_two_pi_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.sum_sq_two_pi_mul

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.not_weightF_le_sq_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.not_weightF_le_sq_mul

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.not_halfWeight_one_sq_le_weightF_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.not_halfWeight_one_sq_le_weightF_zero

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integrable_weightF_of_wInt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integrable_weightF_of_wInt

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.wInt_of_integrable_weightF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.wInt_of_integrable_weightF

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.wSq_le_integral_weightF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.wSq_le_integral_weightF

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integral_weightF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integral_weightF_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.sqrt_integral_weightF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.sqrt_integral_weightF_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.re_inner_lineDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.re_inner_lineDeriv

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.im_inner_lineDeriv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.im_inner_lineDeriv

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.h1Ball_re_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.h1Ball_re_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.h1Ball_im_of_weak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.h1Ball_im_of_weak

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.h1Ball_reOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.h1Ball_reOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.h1Ball_imOp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.h1Ball_imOp

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integral_measureF_real' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integral_measureF_real

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integral_measureF_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integral_measureF_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.le_integral_measureF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.le_integral_measureF

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integral_eq_sum_pou' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.integral_eq_sum_pou

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.sum_setIntegral_le_mul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.sum_setIntegral_le_mul

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.exists_compact_exhaustion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.exists_compact_exhaustion

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.tendsto_eLpNorm_indicator_compl' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.tendsto_eLpNorm_indicator_compl

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.exists_contDiff_eLpNorm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.exists_contDiff_eLpNorm_sub_le

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.measureF_compl_region' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.measureF_compl_region

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.measureF_lt_top_of_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.measureF_lt_top_of_isCompact

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.exists_contDiff_eLpNorm_sub_le_measureF' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.exists_contDiff_eLpNorm_sub_le_measureF

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.weightF_eq_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.weightF_eq_coords

/-- The neighbour ratio at 4a's polar width `δ = 1/34` feeds `le_integral_measureF` on a
neighbourhood: positive ratio, and the pointwise bound on a neighbouring box. -/
example (ch : MathlibExt.Analysis.Scattering.ScatTensorDefs3D.ScatChart) (r xj xj' : ℝ)
    (hxj : 0 < xj) {w z : E3} (hw : |ch.x w - xj| ≤ 1 / 34 * xj)
    (hw' : |ch.x w - xj'| ≤ 1 / 34 * xj') (hz : |ch.x z - xj'| ≤ 1 / 34 * xj') :
    0 < neighbourΛ (1 / 34) (2 * r - 4) ∧
      min (((1 - 1 / 34) * xj) ^ (2 * r - 4)) (((1 + 1 / 34) * xj) ^ (2 * r - 4)) /
        neighbourΛ (1 / 34) (2 * r - 4) ≤ ch.weight r z :=
  ⟨neighbourΛ_pos (by norm_num) (by norm_num) _,
    weight_ge_neighbour ch r (by norm_num) (by norm_num) hxj hw hw' hz⟩

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.min_rpow_le_rpow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.min_rpow_le_rpow

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.x_mem_neighbour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.x_mem_neighbour

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.neighbourΛ_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.neighbourΛ_pos

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.rpow_ge_neighbour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.rpow_ge_neighbour

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.weight_ge_neighbour' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.weight_ge_neighbour

/--
info: 'MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.not_neighbour_in_one_box' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorRigidityConversions3D.not_neighbour_in_one_box
