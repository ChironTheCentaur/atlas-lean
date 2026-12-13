/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBetaDelta

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBetaDelta`

* `β ≤ 1` holds on `ℤ³` with no hypothesis, and `θ > 0` above `p_c` on `ℤ²`.
* `β = 1`, `δ = 2` and `θ(p_c) = 0` instantiate on `ℤ⁷` from their named hypotheses.
* The exponent lemmas are consistent: the profile `p - b` has exponent `1`, and `1 / √n` has tail
  exponent `-1/2`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleBetaDelta

/-- `β ≤ 1` on `ℤ³`, unconditionally: within `1/10`. -/
example : ∀ᶠ p in 𝓝[>] (pc 3 : ℝ),
    Real.log (tbd_theta 3 p) / Real.log (p - pc 3) ≤ 1 + 1 / 10 :=
  tbd_beta_le_one (by norm_num) (by norm_num)

/-- `θ(1) > 0` on `ℤ²`. -/
example : 0 < tbd_theta 2 1 :=
  tbd_theta_pos (by norm_num) (by exact_mod_cast (pc_nontrivial_elementary (le_refl 2)).2) le_rfl

/-- `β = 1` on `ℤ⁷` from the triangle condition and Barsky–Aizenman. -/
example (hBA : tbd_BarskyAizenmanTheorem 7) (hT : tri_TriangleCondition 7) :
    Tendsto (fun p => Real.log (tbd_theta 7 p) / Real.log (p - pc 7)) (𝓝[>] (pc 7 : ℝ)) (𝓝 1) :=
  tbd_beta_eq_one (by norm_num) hBA hT

/-- `θ(p_c) = 0` on `ℤ⁷` under the triangle condition. -/
example (hBA : tbd_BarskyAizenmanTheorem 7) (hT : tri_TriangleCondition 7) :
    tbd_theta 7 (pc 7) = 0 :=
  tbd_theta_pc_eq_zero (by norm_num) hBA hT

/-- `δ = 2` on `ℤ⁷` from both tail bounds and the triangle condition. -/
example (hAB : tbd_AizenmanBarskyTail 7) (hBA : tbd_BarskyAizenmanTail 7)
    (hT : tri_TriangleCondition 7) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail 7 (pc 7) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tbd_delta_eq_two hAB hBA hT

/-- The linear profile `p ↦ p - b` has exponent exactly `1` at `b⁺`: the hypotheses of
`tbd_log_ratio_tendsto_one` are consistent. -/
example (b : ℝ) :
    Tendsto (fun p => Real.log (p - b) / Real.log (p - b)) (𝓝[>] b) (𝓝 1) :=
  tbd_log_ratio_tendsto_one (f := fun p => p - b) one_pos one_pos
    (Eventually.of_forall fun p => by simp) (Eventually.of_forall fun p => by simp)

/-- The tail `1 / √n` has exponent `-1/2`. -/
example : Tendsto (fun n : ℕ => Real.log (1 / Real.sqrt n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tbd_log_ratio_sqrt_tendsto (g := fun n => 1 / Real.sqrt n) one_pos one_pos
    (Eventually.of_forall fun _ => le_rfl) (Eventually.of_forall fun _ => le_rfl)

end MathlibExtTest.Probability.Percolation.TriangleBetaDelta
