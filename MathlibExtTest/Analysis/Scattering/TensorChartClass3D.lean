/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

import MathlibExt.Analysis.Scattering.TensorChartClass3D

/-!
# Tests for `MathlibExt.Analysis.Scattering.TensorChartClass3D`

* A class exists: `r ∈ [1, 2]`, `d ∈ [1/2, 1]`, `l₂ = 4 > 1 + 1 + 1`, every constant positive.
* Membership is satisfiable for the Euclidean metric with an empty collar (fields 1 and 5 checked
  with real numbers: `s₀Lim 2 1 = 3`, `hcLim 2 1 = 16`); the collar fields are vacuous here.
* `d ≤ 1` follows from membership.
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
  l₂ := 4
  lt := 1
  lw := 1
  lℓ := 1
  B := 1
  cG := 1
  xext := 1
  κmin := 1
  m₁ := 1
  m₂ := 1
  m₃ := 1
  m₄ := 1
  rlo_pos := one_pos
  rlo_le := by norm_num
  dlo_pos := by norm_num
  dlo_le := by norm_num
  dhi_le_one := le_rfl
  lt_pos := one_pos
  lw_pos := one_pos
  lℓ_pos := one_pos
  lateral_room := by norm_num
  B_nonneg := zero_le_one
  cG_pos := one_pos
  xext_pos := one_pos
  κmin_pos := one_pos
  m₁_pos := one_pos
  m₂_pos := one_pos
  m₃_pos := one_pos
  m₄_pos := one_pos

example : K₀.Mem (LinearIsometryEquiv.refl ℝ E3) 2 1 (fun _ => innerSL ℝ) ∅ fun _ => 0 where
  rr_mem := by simp [K₀]
  d_mem := by simp [K₀]; norm_num
  smooth := contDiff_const
  symm _ u w := real_inner_comm w u
  c4 _ h := h.elim
  coercive _ h := h.elim
  xt_smooth := contDiffOn_const
  convex _ h := h.elim
  s₀_margin := by simp [K₀, ChartClass.s₀Lim]; norm_num
  hc_margin := by simp [K₀, ChartClass.hcLim]; norm_num

example {O : E3 ≃ₗᵢ[ℝ] E3} {rr d : ℝ} {G} {U : Set E3} {xt : E3 → ℝ}
    (h : K₀.Mem O rr d G U xt) : d ≤ 1 := h.d_le_one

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
info: 'MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.of_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MathlibExt.Analysis.Scattering.TensorChartClass3D.ChartClass.Mem.of_le

end MathlibExtTest.Analysis.Scattering.TensorChartClass3D
