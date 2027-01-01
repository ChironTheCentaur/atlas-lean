/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorChartClass3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TensorChartClass3D`

* A class exists: `r ∈ [1, 2]`, `d ∈ [1/2, 1]`, `l₂ = 3 > 1/10 + 1/2 + 2` (the plan owner's
  witness), every constant positive.
* The empty collar is never admitted (K4). Membership of a real cap with a curved collar is
  NOT checked here; the ClassBridge for the shell family will supply it.
* `d ≤ 1` follows from membership.
* Control: the metric `G(u, v) = u₀ v₀` (flat in two directions) fails membership at any collar
  point (`not_mem_of_flat`).
* Axiom guards.
-/

namespace MathlibExtTest.Analysis.Scattering.TensorChartClass3D

open Set
open MathlibExt.Analysis.Scattering.ScatTensorDefs3D (E3)
open MathlibExt.Analysis.Scattering.TensorChartClass3D

/-- A concrete class. -/
noncomputable def K₀ : ChartClass where
  rlo := 1
  rhi := 2
  dlo := 1 / 2
  dhi := 1
  l₂ := 3
  lt := 1 / 10
  lw := 1 / 2
  lℓ := 1
  B := 1
  cG := 1
  xext := 1
  κmin := 1
  Bx := 1
  cx := 1
  m₁ := 1
  m₂ := 1
  m₃ := 1
  m₄ := 1
  rlo_pos := one_pos
  rlo_le := by norm_num
  dlo_pos := by norm_num
  dlo_le := by norm_num
  dhi_le_one := le_rfl
  lt_pos := by norm_num
  lw_pos := by norm_num
  lℓ_pos := one_pos
  lateral_room := by norm_num
  B_nonneg := zero_le_one
  cG_pos := one_pos
  xext_pos := one_pos
  κmin_pos := one_pos
  cx_pos := one_pos
  m₁_pos := one_pos
  m₂_pos := one_pos
  m₃_pos := one_pos
  m₄_pos := one_pos
  ηbar := 1
  ηbar_pos := one_pos
  d_ceiling := by norm_num

/-- A class for #1624's shell (REVIEW_1718_K4K5): `x_ext < r₋` and `r₊ + x_ext < R = 3`, so the
collar balls stay inside the shell and away from the origin. -/
noncomputable def Kshell : ChartClass :=
  { K₀ with xext := 1 / 2, xext_pos := by norm_num }

example : Kshell.xext < Kshell.rlo ∧ Kshell.rhi + Kshell.xext < 3 := by
  simp only [Kshell, K₀]; norm_num

/-- Control (K6): a collar missing one point of an admitted cap is not admitted. -/
example {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G} {U : Set E3} {xt : E3 → ℝ} {w : E3}
    (hw : w ∈ MathlibExt.Analysis.Scattering.PolarCapScatChart3D.region O rr d 1 (K₀.l₂ * 1))
    (hout : MathlibExt.Analysis.Scattering.PolarCapScatChart3D.Ψ O rr d 1 w ∉ U) :
    ¬ K₀.Mem O rr d G U xt :=
  ChartClass.not_mem_of_cap_point_outside ⟨one_pos, le_rfl⟩ hw hout

/-- Control (K4): the empty collar is never admitted. -/
example : ¬ K₀.Mem (LinearIsometryEquiv.refl ℝ E3) 2 1 (fun _ => innerSL ℝ) ∅ fun _ => 0 :=
  ChartClass.not_mem_empty_collar

example {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G} {U : Set E3} {xt : E3 → ℝ}
    (h : K₀.Mem O rr d G U xt) : d ≤ 1 := h.d_le_one

/-- The class carries the four-square lateral room `lt + lw + 2 < l₂`. -/
example (K : ChartClass) : K.lt + K.lw + 2 < K.l₂ := K.lateral_room

/-- The flat metric `u₀ v₀` is in no class with a nonempty collar. -/
example (K : ChartClass) (O : E3 ≃ₗᵢ[ℝ] E3) (rr d : ℝ) (xt : E3 → ℝ) :
    ¬ K.Mem O rr d (fun _ => (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).smulRight
      (innerSL ℝ (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))) {0} xt :=
  ChartClass.not_mem_of_flat (z := 0) rfl (u := EuclideanSpace.single 1 1)
    (fun h => by simpa using congrArg (fun v : E3 => v 1) h)
    (by simp [EuclideanSpace.inner_single_left])

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.not_mem_of_flat'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.not_mem_of_flat

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.not_mem_empty_collar'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.not_mem_empty_collar

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.l₂_pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.l₂_pos

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.d_le_one'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.d_le_one

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.pos'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.pos

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.not_mem_of_cap_point_outside'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.not_mem_of_cap_point_outside

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.c4_cap'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.c4_cap

/--
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.of_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.of_le

end MathlibExtTest.Analysis.Scattering.TensorChartClass3D
