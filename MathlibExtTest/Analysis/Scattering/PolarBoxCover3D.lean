/-
Copyright (c) 2027 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
import MathlibExt.Analysis.Scattering.PolarBoxCover3D

namespace MathlibExtTest.Analysis.Scattering.PolarBoxCover3D

open MathlibExt.Analysis.Scattering.PolarBoxCover3D
open MathlibExt.Analysis.Scattering.PolarCapScatChart3D (s₀ xc)

/-- The overlap constant is the explicit `33 · 9 · 9`. -/
example : ovlNum = 33 * 9 * 9 := rfl

/-- The row heights: `t_n = 4/(n L)`, e.g. `t_4 = 1` at `L = 1`. -/
example : rowT 1 4 = 1 := by norm_num [rowT]

/-- Non-vacuity of the cover: the point `w = (log 2, 0, 0)` of the chart `r = 1, d = 0, η = 0`
(`s₀ = 1`, `x(w) = 1`) meets every hypothesis of `exists_ctr_cover` at `L = 1`. -/
example : ∃ k : ℕ × ℤ × ℤ, 0 < k.1 ∧ rowT 1 k.1 ≤ xc 1 0 0 (!₂[Real.log 2, 0, 0]) ∧
    xc 1 0 0 (!₂[Real.log 2, 0, 0]) ≤ 2 * rowT 1 k.1 ∧
    ∃ Z ∈ MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.boxSet ((1 : ℝ) / 2),
      MathlibExt.Analysis.Scattering.PolarBoxDeviation3D.polarBox 1 0 0 (ctrOf 1 0 0 1 k) Z =
        !₂[Real.log 2, 0, 0] := by
  have hx : xc 1 0 0 (!₂[Real.log 2, 0, 0]) = 1 := by
    simp [xc, s₀, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  exact exists_ctr_cover (r := 1) (d := 0) (η := 0) (by norm_num [s₀]) one_pos
    (by rw [hx]; norm_num) (by rw [hx]; norm_num)

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxCover3D.exists_ctr_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_ctr_cover

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxCover3D.norm_Ψ_ctr_sq_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms norm_Ψ_ctr_sq_le

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxCover3D.ctr_level_class' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ctr_level_class

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxCover3D.card_ovlFinset_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms card_ovlFinset_le

/--
info: 'MathlibExt.Analysis.Scattering.PolarBoxCover3D.mem_ovlFinset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mem_ovlFinset

end MathlibExtTest.Analysis.Scattering.PolarBoxCover3D
