/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleThetaPc

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleThetaPc`

* `∇(p_c) < ∞ → θ(p_c) = 0` on `ℤ⁵`.
* `θ(p)² ≤ ℙ_p(0 ↔ y)` on `ℤ²` at `p = 3/4`.
* Harris for `{|C(y)| ≥ 7}` and `{|C(z)| ≥ 7}` on `ℤ³`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice

namespace MathlibExtTest.Probability.Percolation.TriangleThetaPc

/-- The triangle condition forces `θ(p_c) = 0` on `ℤ⁵`. -/
example (hT : tri_TriangleCondition 5) : tbd_theta 5 (pc 5) = 0 :=
  ttp_theta_pc_eq_zero (by norm_num) hT

/-- `θ(3/4)² ≤ ℙ_{3/4}(0 ↔ y)` on `ℤ²`. -/
example (y : Site 2) (hp : (3 / 4 : NNReal) ≤ 1) :
    theta 2 (3 / 4) hp ^ 2 ≤
      (bernoulliProductMeasure (E := Sym2 (Site 2)) (3 / 4) hp).real
        {ω | Connected 2 ω (origin 2) y} :=
  ttp_theta_sq_le_conn (by norm_num) hp (origin 2) y

/-- Harris for cluster sizes on `ℤ³`. -/
example (p : NNReal) (hp : p ≤ 1) (y z : Site 3) :
    (bernoulliProductMeasure (E := Sym2 (Site 3)) p hp).real
        {ω | ((7 : ℕ) : ℕ∞) ≤ (cluster 3 ω y).encard} *
      (bernoulliProductMeasure (E := Sym2 (Site 3)) p hp).real
        {ω | ((7 : ℕ) : ℕ∞) ≤ (cluster 3 ω z).encard} ≤
      (bernoulliProductMeasure (E := Sym2 (Site 3)) p hp).real
        ({ω | ((7 : ℕ) : ℕ∞) ≤ (cluster 3 ω y).encard} ∩
          {ω | ((7 : ℕ) : ℕ∞) ≤ (cluster 3 ω z).encard}) :=
  ttp_harris_tail hp 7 y z

end MathlibExtTest.Probability.Percolation.TriangleThetaPc
