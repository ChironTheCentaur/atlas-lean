/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleBAUpper

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleBAUpper`

* The ghost second-moment bound gives `M(p_c, h) ≤ C √h` on `ℤ⁷`.
* `∂_h M = H` on `ℤ²` at `p = 1/2`.
* The `1/H²` inequality on the explicit solution `H(h) = 1/√(2h)`, `Q = H³`.
* Lemma 9.1 with a small triangle gives `δ = 2` on `ℤ⁷`; the magnetization bound gives the
  pointwise lower tail on `ℤ³`.
* The `M²` inequality on the explicit solution `M(h) = √(2h)`, `H = 1/√(2h)`, `κ = 1`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleBAUpper

/-- The magnetization bound on `ℤ⁷` from the ghost second-moment bound. -/
example (hG : tbu_GhostSecondMoment 7) : tmg_BarskyAizenmanMag 7 :=
  tbu_barskyAizenmanMag (by norm_num) hG

/-- The field derivative of the magnetization on `ℤ²` at `p = 1/2`, `h = 3`. -/
example : HasDerivAt (tmg_mag 2 (1 / 2)) (tbu_H 2 (1 / 2) 3) 3 :=
  tbu_hasDerivAt_mag (1 / 2) (by norm_num)

/-- The `1/H²` inequality is sharp on `H(h) = 1/√(2h)`, `Q = H³`, `c = 1`: `2 h H(h)² ≤ 1`. -/
example (H : ℝ → ℝ) (hder : ∀ s, 0 < s → HasDerivAt H (-(H s ^ 3)) s)
    (hpos : ∀ s, 0 < s → 0 < H s) : 2 * 1 * 5 * H 5 ^ 2 ≤ 1 :=
  tbu_ode_sq (by norm_num) hder (fun s hs _ => hpos s hs) (fun s _ _ => by rw [one_mul])

/-- `δ = 2` on `ℤ⁷` from Lemma 9.1 when `∇^max < ∞` and `κ(p_c) > 0`. -/
example (hL : tbu_HvdHLemma91 7) (hfin : tbu_triMax 7 (pc 7) < ⊤)
    (hκ : 0 < tbu_kappa 7 (pc 7) (tbu_triMax 7 (pc 7)).toReal) :
    Tendsto (fun n : ℕ => Real.log (tbd_tail 7 (pc 7) n) / Real.log n) atTop (𝓝 (-1 / 2)) :=
  tbu_delta_eq_two_of_HvdH (by norm_num) hL hfin hκ

/-- The pointwise lower tail on `ℤ³` from the magnetization bound. -/
example (hM : tmg_BarskyAizenmanMag 3) (hT : tri_TriangleCondition 3) :
    tbd_AizenmanBarskyTail 3 :=
  tbu_aizenmanBarskyTail_of_mag (by norm_num) hM hT

/-- The `M²` inequality is sharp on `M(h) = √(2h)`, `H(h) = 1/√(2h)`, `κ = 1`. -/
example (M H : ℝ → ℝ) (hder : ∀ s, 0 < s → HasDerivAt M (H s) s)
    (hMH : ∀ s, 0 < s → M s * H s = 1) (hlim : Tendsto M (𝓝[>] 0) (𝓝 0)) :
    M 5 ^ 2 ≤ 2 * 5 / 1 :=
  tbu_ode_magSq one_pos (by norm_num) hder (fun s hs _ => by rw [hMH s hs, one_mul]) hlim

end MathlibExtTest.Probability.Percolation.TriangleBAUpper
