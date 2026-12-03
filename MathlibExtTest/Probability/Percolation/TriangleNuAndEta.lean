/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleNuAndEta

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleNuAndEta`

* Harris for connections and the axis mass: supermultiplicativity, the a priori bound, Fekete,
  positivity below `p_c` on `ℤ³`.
* Simon–Lieb at `p_c` on `ℤ³`: sphere sums are at least `1/6`, so a power law forces `η ≤ 1`.
* One-arm decay on `ℤ³` gives `τ ≤ e^{-c ‖x‖_∞}`, `χ ≤ K₃ c⁻³` and `c³ ≤ 6 K₃ (p_c - p)`.
* Fisher's inequality on `ℤ⁴`, and `ν ≥ 1/2` on `ℤ²`.
-/

@[expose] public section

open Set Filter Topology StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Percolation.TriangleNuAndEta

/-- Harris for connections on `ℤ³`. -/
example (p : ℝ) (o x z : Site 3) :
    tri_conn 3 p o x * tri_conn 3 p x z ≤ tri_conn 3 p o z :=
  tne_conn_mul_le p o x z

/-- The a priori bound `τ(0, 5 e_1) ≤ e^{-5 m(p)}` on `ℤ³`. -/
example {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    tri_conn 3 p (origin 3) (tne_axis (d := 3) (by norm_num) 5) ≤
      Real.exp (-(tne_mass (d := 3) (by norm_num) p * (5 : ℕ))) :=
  tne_conn_axis_le_exp _ hp0 hp1 5

/-- Fekete: `-log τ(0, n e_1)/n → m(p)` on `ℤ³`. -/
example {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => tne_cost (d := 3) (by norm_num) p n / n) atTop
      (𝓝 (tne_mass (d := 3) (by norm_num) p)) :=
  tne_tendsto_mass _ hp0 hp1

/-- The mass is positive below `p_c` on `ℤ³`. -/
example {p : ℝ} (hp0 : 0 < p) (hp : p < pc 3) : 0 < tne_mass (d := 3) (by norm_num) p :=
  tne_mass_pos _ hp0 hp

/-- Simon–Lieb at `p_c` on `ℤ³`: every sphere sum is at least `1/6`. -/
example (n : ℕ) : 1 / (2 * (3 : ℕ)) ≤ ∑ x ∈ tne_shell 3 n, tri_conn 3 (pc 3) (origin 3) x :=
  tne_shell_sum_ge (by norm_num) n

/-- `η ≤ 1` on `ℤ³` from a power-law upper bound at `p_c`. -/
example {A η : ℝ}
    (hτ : ∀ x : Site 3, 1 ≤ supNorm x →
      tri_conn 3 (pc 3) (origin 3) x ≤ A * (supNorm x : ℝ) ^ (-(((3 : ℕ) : ℝ) - 2 + η))) :
    η ≤ 1 :=
  tne_eta_le_one (by norm_num) hτ

/-- One-arm decay gives `c³ ≤ 6 K₃ (p_c - p)` on `ℤ³`. -/
example {p : ℝ} (hp0 : 0 ≤ p) (hp : p < pc 3) (hp' : p.toNNReal ≤ 1) {c C : ℝ}
    (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hdec : ∀ n, crossProb 3 p.toNNReal hp' n ≤ C * Real.exp (-c * n)) :
    c ^ 3 ≤ 2 * (3 : ℕ) * tne_K 3 * ((pc 3 : ℝ) - p) :=
  tne_decayRate_pow_le (by norm_num) hp0 hp hp' hc0 hc1 hdec

/-- Fisher's inequality on `ℤ⁴`. -/
example {A B η ν : ℝ} (hη : η ≤ 2) (hA : 0 ≤ A) (hB : 0 ≤ B) (ξ : ℝ → ℝ)
    (hscal : ∀ᶠ p in 𝓝[<] (pc 4 : ℝ), tri_chi 4 p ≤ A * ξ p ^ (2 - η))
    (hξ : ∀ᶠ p in 𝓝[<] (pc 4 : ℝ), 0 ≤ ξ p ∧ ξ p ≤ B * ((pc 4 : ℝ) - p) ^ (-ν)) :
    1 ≤ (2 - η) * ν :=
  tne_fisher (by norm_num) hη hA hB ξ hscal hξ

/-- `ν ≥ 1/2` on `ℤ²`. -/
example : tne_MeanFieldCorrLength 2 := tne_meanFieldCorrLength_two

end MathlibExtTest.Probability.Percolation.TriangleNuAndEta
