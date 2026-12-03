/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleMagnetization

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleMagnetization`

* `θ ≤ M ≤ 1` on `ℤ²`, and the tail-magnetization comparison at `h = 1/n` on `ℤ³`.
* `δ = 2` and `θ(p_c) = 0` on `ℤ⁷` from the Barsky–Aizenman magnetization bound.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleMagnetization

/-- `θ(p) ≤ M(p, h) ≤ 1` on `ℤ²` at `p = 1/2`, `h = 1`. -/
example : tbd_theta 2 (1 / 2) ≤ tmg_mag 2 (1 / 2) 1 ∧ tmg_mag 2 (1 / 2) 1 ≤ 1 :=
  ⟨tmg_theta_le_mag (by norm_num) one_pos, tmg_mag_le_one 2 _ one_pos⟩

/-- `(1 - e^{-1}) ℙ_p(|C| ≥ 10) ≤ M(p, 1/10)` on `ℤ³`. -/
example (p : ℝ) : (1 - Real.exp (-1)) * tbd_tail 3 p 10 ≤ tmg_mag 3 p (1 / 10) :=
  tmg_tail_le_mag' p (by norm_num) (by norm_num)

/-- `δ = 2` on `ℤ⁷` from the tail lower bound, the magnetization bound and `∇(p_c) < ∞`. -/
example (hAB : tbd_AizenmanBarskyTail 7) (hM : tmg_BarskyAizenmanMag 7)
    (hT : tri_TriangleCondition 7) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail 7 (pc 7) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tmg_delta_eq_two hAB hM hT

/-- `θ(p_c) = 0` on `ℤ⁷` from the magnetization bound. -/
example (hM : tmg_BarskyAizenmanMag 7) (hT : tri_TriangleCondition 7) : tbd_theta 7 (pc 7) = 0 :=
  tmg_theta_pc_eq_zero hM hT

/-- The tail lower bound gives a magnetization lower bound on `ℤ⁷`. -/
example (hAB : tbd_AizenmanBarskyTail 7) :
    ∃ c' > 0, ∀ h : ℝ, 0 < h → h ≤ 1 → c' * Real.sqrt h ≤ tmg_mag 7 (pc 7) h :=
  tmg_mag_ge_of_tail hAB

end MathlibExtTest.Probability.Percolation.TriangleMagnetization
