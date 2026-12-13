/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Percolation.TriangleExponents

/-!
# Tests for `MathlibExt.Probability.Percolation.TriangleExponents`

* `χ ≥ 1` at `p_c(2)/2` on `ℤ²`.
* The mean-field profile `f(p) = 1/(1 - p)` solves `f' = f²` on `[0, 1)`, so both integrated
  inequalities hold with constant `1` and both bounds of section A are attained: the hypotheses of
  the exponent theorems are consistent and the constants are sharp.
* The exponent theorems instantiate on `ℤ³`.
* `χ → ∞` at `p_c` on `ℤ²` and `ℤ³` with no hypothesis; `γ ≥ 1` on `ℤ³` from Russo–BK alone.
* The mean-field profile satisfies the one-step increment bound, so the reduction applies to it;
  `χ` is monotone; `γ ≥ 1` on `ℤ³` from the increment bound.
-/

@[expose] public section

open Set Filter StatMech StatMech.Percolation StatMech.Lattice
open scoped NNReal Topology

namespace MathlibExtTest.Probability.Percolation.TriangleExponents

/-- `χ(p_c(2)/2) ≥ 1` on `ℤ²`. -/
example : 1 ≤ tri_chi 2 ((pc 2 : ℝ) / 2) := by
  have hpc : (0 : ℝ) < pc 2 := by exact_mod_cast pc_pos (d := 2) (by norm_num)
  exact tri_one_le_chi (by norm_num) (by positivity) (by linarith)

/-- The mean-field profile `1/(1 - p)`. -/
noncomputable def mf (p : ℝ) : ℝ := (1 - p)⁻¹

lemma mf_hasDerivAt {t : ℝ} (ht : t < 1) : HasDerivAt mf (mf t ^ 2) t := by
  have h := ((hasDerivAt_id t).const_sub 1).inv (sub_pos.mpr ht).ne'
  have hf : mf = fun x => (1 - id x)⁻¹ := rfl
  rw [hf]
  convert h using 1
  simp [inv_pow, div_eq_mul_inv]

lemma mf_pos {t : ℝ} (ht : t < 1) : 0 < mf t := inv_pos.mpr (sub_pos.mpr ht)

/-- `f' ≤ 1 · f²` for the mean-field profile, integrated. -/
example {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1) :
    (mf p)⁻¹ - (mf q)⁻¹ ≤ 1 * (q - p) :=
  tri_inv_sub_inv_le_of_deriv_le (a := 0) (b := 1) (f' := fun t => mf t ^ 2)
    (fun t ht => mf_hasDerivAt ht.2) (fun t ht => mf_pos ht.2) (fun t _ => by simp) hp hpq hq

/-- `f' ≥ 1 · f²` for the mean-field profile, integrated. -/
example {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1) :
    1 * (q - p) ≤ (mf p)⁻¹ - (mf q)⁻¹ :=
  tri_le_inv_sub_inv_of_le_deriv (a := 0) (b := 1) (f' := fun t => mf t ^ 2)
    (fun t ht => mf_hasDerivAt ht.2) (fun t ht => mf_pos ht.2) (fun t _ => by simp) hp hpq hq

/-- Both bounds are attained by the mean-field profile: `mf p = (1 · (1 - p))⁻¹`. -/
example (p : ℝ) : mf p = (1 * (1 - p))⁻¹ := by simp [mf]

/-- The exponent of the mean-field profile is `1`. -/
example : Tendsto (fun p => Real.log (mf p) / Real.log (1 / (1 - p))) (𝓝[<] 1) (𝓝 1) := by
  refine tri_log_ratio_tendsto_one (k₁ := 1) (k₂ := 1) one_pos one_pos ?_ ?_ <;>
  · filter_upwards with p
    simp [mf, one_div]

/-- `γ ≥ 1` on `ℤ³` from the Russo–BK inequality and the divergence of `χ`. -/
example (hR : tri_RussoBKBound 3) (hB : tri_ChiBlowsUp 3) :
    ∀ᶠ p in 𝓝[<] (pc 3 : ℝ),
      1 - 1 / 10 ≤ Real.log (tri_chi 3 p) / Real.log (1 / ((pc 3 : ℝ) - p)) :=
  tri_gamma_ge_one (by norm_num) hR hB (by norm_num)

/-- `γ = 1` on `ℤ³` under the triangle condition and the Aizenman–Newman theorem. -/
example (hR : tri_RussoBKBound 3) (hB : tri_ChiBlowsUp 3)
    (hAN : tri_AizenmanNewmanTheorem 3) (hT : tri_TriangleCondition 3) :
    Tendsto (fun p => Real.log (tri_chi 3 p) / Real.log (1 / ((pc 3 : ℝ) - p)))
      (𝓝[<] (pc 3 : ℝ)) (𝓝 1) :=
  tri_gamma_eq_one_of_triangle (by norm_num) hR hB hAN hT

/-- `χ(p) → ∞` as `p ↑ p_c` on `ℤ²` and `ℤ³`, with no hypothesis. -/
example : tri_ChiBlowsUp 2 := tri_chiBlowsUp le_rfl
example : tri_ChiBlowsUp 3 := tri_chiBlowsUp (by norm_num)

/-- `γ ≥ 1` on `ℤ³` from the Russo–BK inequality alone. -/
example (hR : tri_RussoBKBound 3) :
    ∀ᶠ p in 𝓝[<] (pc 3 : ℝ),
      1 - 1 / 10 ≤ Real.log (tri_chi 3 p) / Real.log (1 / ((pc 3 : ℝ) - p)) :=
  tri_gamma_ge_one_of_russoBK (by norm_num) hR (by norm_num)

/-- On `ℤ²`, `∑_{n ≤ 5} φ_p(Λ_n) ≤ 4 χ(p)` at `p = p_c(2)/2`. -/
example (hp' : ((pc 2 : ℝ) / 2).toNNReal ≤ 1) :
    ∑ n ∈ Finset.range 6, phi 2 ((pc 2 : ℝ) / 2).toNNReal hp' (boxFinset 2 n) ≤
      2 * (2 : ℕ) * tri_chi 2 ((pc 2 : ℝ) / 2) := by
  have hpc : (0 : ℝ) < pc 2 := by exact_mod_cast pc_pos (d := 2) (by norm_num)
  exact tri_sum_phi_box_le (by norm_num) (by positivity) (by linarith) hp' 5

/-- The mean-field profile satisfies the one-step increment bound with constant `1`. -/
lemma mf_increment {p q : ℝ} (hpq : p ≤ q) (hq : q < 1) :
    mf q - mf p ≤ 1 * (q - p) * mf q ^ 2 := by
  have h1 : 0 < 1 - q := by linarith
  have h2 : 0 < 1 - p := by linarith
  have e : mf q - mf p = (q - p) / ((1 - p) * (1 - q)) := by
    unfold mf; field_simp; ring
  rw [e, one_mul, mf, inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ q - p := by linarith
  nlinarith [mul_nonneg this h1.le]

/-- So the increment-to-integrated reduction applies to it. -/
example {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : q < 1) :
    (mf p)⁻¹ - (mf q)⁻¹ ≤ 1 * (q - p) :=
  tri_inv_sub_inv_le_of_increment (a := 0) (b := 1) zero_le_one (fun t ht => mf_pos ht.2)
    (fun s hs t ht hst => inv_anti₀ (by linarith [ht.2]) (by linarith))
    (fun p q _ hpq hq => mf_increment hpq hq) hp hpq hq

/-- `χ` is nondecreasing below `p_c` on `ℤ²`. -/
example : MonotoneOn (tri_chi 2) (Ico 0 (pc 2 : ℝ)) := tri_chi_monotoneOn (by norm_num)

/-- `γ ≥ 1` on `ℤ³` from the one-step increment bound. -/
example (hI : tri_ChiIncrementBound 3) :
    ∀ᶠ p in 𝓝[<] (pc 3 : ℝ),
      1 - 1 / 10 ≤ Real.log (tri_chi 3 p) / Real.log (1 / ((pc 3 : ℝ) - p)) :=
  tri_gamma_ge_one_of_increment (by norm_num) hI (by norm_num)

end MathlibExtTest.Probability.Percolation.TriangleExponents
