/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D

/-!
# Tests for `ThinCapUnchartLip3D` (`BR-13`, piece `A4`)

* Smoke tests at `h = c = 1`, `ζ = 0`, where `unchart 1 1 0 = e₂` and `arg = 1`: the derivative,
  `C¹`, the cancellation and the norm bound (with `m = R = 1`) all fire.
* Value checks: `unchartD 1 1 0` fixes `e₀` and `e₂`; at `h = 4` the cancellation is `4 v₂`,
  not `v₂`.
* Negative control: `unchartD 1 1 0 ≠ 0`, so the norm bound is not about the zero map.
* Axiom guards for every theorem of the module.
-/

open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

lemma argU_one : argU 1 1 (0 : E3) = 1 := by simp [argU, tanSq]

lemma unchart_one : unchart 1 1 (0 : E3) = EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [unchart, tanSq]

/-! ## Smoke tests -/

example : HasFDerivAt (unchart 1 1) (unchartD 1 1 0) (0 : E3) :=
  hasFDerivAt_unchart (by rw [argU_one]; exact one_pos)

example : ContDiffAt ℝ 1 (unchart 1 1) (0 : E3) :=
  contDiffAt_one_unchart (by rw [argU_one]; exact one_pos)

example (v : E3) : inner ℝ (unchart 1 1 (0 : E3)) (unchartD 1 1 0 v) = 1 * v 2 :=
  inner_unchart_unchartD zero_le_one (by rw [argU_one]; exact one_pos) v

example : ‖unchartD 1 1 (0 : E3)‖ ≤ √1 * (1 + (√1 + 1) / 1) :=
  norm_unchartD_le one_pos one_pos (by rw [unchart_one]; simp)
    (by rw [unchart_one, PiLp.norm_single, norm_one])

/-! ## Value checks -/

lemma unchartD_one_e0 :
    unchartD 1 1 (0 : E3) (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  rw [unchartD_apply, argU_one]
  ext i; fin_cases i <;> simp

example : unchartD 1 1 (0 : E3) (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
  rw [unchartD_apply, argU_one]
  ext i; fin_cases i <;> simp

/-- At `h = 4`, `c = 2`, `ζ = 0` (`arg = 4`), the cancellation gives `4 v₂`. -/
example : inner ℝ (unchart 4 2 (0 : E3)) (unchartD 4 2 0 (EuclideanSpace.single 2 1)) = 4 := by
  have h : 0 < argU 4 2 (0 : E3) := by simp [argU, tanSq]
  simpa using inner_unchart_unchartD (by norm_num) h (EuclideanSpace.single 2 1)

/-! ## Negative control -/

/-- **The bound is about a nonzero map**: `unchartD 1 1 0` moves `e₀` to `e₀`. -/
example : unchartD 1 1 (0 : E3) ≠ 0 := by
  intro h
  have := unchartD_one_e0
  rw [h, zero_apply] at this
  have h2 := congrArg (fun x : E3 => x 0) this
  simp at h2

/-! ## The cap point (`G1`–`G5`)

`O = id`, `x₁ = e₂`, `ρ = d = h = c = 1`, `ζ = (3/2) e₂`: `unchart = 2 e₂`, so `capZ ζ = x₁`. -/

lemma capZ_ex : capZ (LinearIsometryEquiv.refl ℝ E3) (EuclideanSpace.single 2 1) 1 1 1
    (EuclideanSpace.single 2 (3 / 2)) = EuclideanSpace.single 2 1 := by
  have hu : unchart 1 1 (EuclideanSpace.single 2 (3 / 2) : E3) = EuclideanSpace.single 2 2 := by
    ext i; fin_cases i <;> simp [unchart, tanSq]
    norm_num
  rw [capZ, hu]
  change EuclideanSpace.single 2 2 - (1 : ℝ) • EuclideanSpace.single 2 1 = _
  ext i; fin_cases i <;> simp
  norm_num

lemma hζ_ex : ‖capZ (LinearIsometryEquiv.refl ℝ E3) (EuclideanSpace.single 2 1) 1 1 1
    (EuclideanSpace.single 2 (3 / 2)) - EuclideanSpace.single 2 1‖ ≤ 1 / 4 := by
  rw [capZ_ex, sub_self, norm_zero]; norm_num

lemma hO_ex : (LinearIsometryEquiv.refl ℝ E3) (EuclideanSpace.single 2 1) =
    (1 : ℝ) • EuclideanSpace.single 2 1 := by simp

lemma hx_ex : ‖(EuclideanSpace.single 2 1 : E3)‖ = 1 := by rw [PiLp.norm_single, norm_one]

/-- `G2` fires: the chart inverts the cap point. -/
example : chart 1 1 ((LinearIsometryEquiv.refl ℝ E3)
    (capZ (LinearIsometryEquiv.refl ℝ E3) (EuclideanSpace.single 2 1) 1 1 1
      (EuclideanSpace.single 2 (3 / 2)) + (1 : ℝ) • EuclideanSpace.single 2 1)) =
    EuclideanSpace.single 2 (3 / 2) :=
  (capZ_good one_pos one_pos hx_ex hO_ex one_pos le_rfl hζ_ex).2.2.2.2

/-- `G3` fires: the norm bound `√1 (7 + 2/1)`. -/
example : ‖capZD (LinearIsometryEquiv.refl ℝ E3) 1 1 (EuclideanSpace.single 2 (3 / 2))‖ ≤
    √1 * (7 + 2 / 1) :=
  (capZ_deriv one_pos le_rfl one_pos hx_ex hO_ex one_pos le_rfl hζ_ex).2.2.1

/-- `G4` fires on the diagonal pair. -/
example : ‖(capZD (LinearIsometryEquiv.refl ℝ E3) 1 1 (EuclideanSpace.single 2 (3 / 2))).prodMap
    (capZD (LinearIsometryEquiv.refl ℝ E3) 1 1 (EuclideanSpace.single 2 (3 / 2)))‖ ≤
    √1 * (7 + 2 / 1) :=
  (capZ_pair one_pos le_rfl one_pos hx_ex hO_ex one_pos le_rfl hζ_ex hζ_ex).1

/-- `G5` fires. -/
example : Continuous (capZ (LinearIsometryEquiv.refl ℝ E3) (EuclideanSpace.single 2 1) 1 1 1) :=
  continuous_capZ _ _ _ _ _

/-- **Negative control for `G1`**: without `‖z - x₁‖ ≤ ρ/4` the height bound fails (`z = -x₁`
lifts to `0`). -/
example : ¬ (1 / 2 : ℝ) ≤ (LinearIsometryEquiv.refl ℝ E3)
    (-EuclideanSpace.single 2 1 + (1 : ℝ) • EuclideanSpace.single 2 1) 2 := by
  simp

/-! ## Axiom guards -/

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.tanP_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms tanP_apply

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.argD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms argD_apply

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.unchartD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unchartD_apply

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.unchart_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms unchart_eq

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.hasFDerivAt_argU' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_argU

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.hasFDerivAt_unchart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_unchart

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.contDiffAt_one_unchart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_one_unchart

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.inner_unchart_unchartD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_unchart_unchartD

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.norm_unchartD_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_unchartD_le

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.capZD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capZD_apply

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.norm_capZD_apply' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_capZD_apply

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.capZ_add' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms capZ_add

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.cap_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms cap_upper

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.capZ_good' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capZ_good

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.hasFDerivAt_capZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hasFDerivAt_capZ

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.contDiffAt_one_capZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms contDiffAt_one_capZ

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.norm_capZD_le'' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms norm_capZD_le'

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.inner_capZ_capZD' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms inner_capZ_capZD

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.capZ_deriv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capZ_deriv

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.capZ_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms capZ_pair

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.continuous_unchart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_unchart

/--
info: 'MathlibExt.Analysis.Scattering.ThinCapUnchartLip3D.continuous_capZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms continuous_capZ
