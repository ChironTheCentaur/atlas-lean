/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.InverseBornSeries
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# `[1/1]` Padé Summation of the Born Series (Track Y, rung Y2)

The Born series of a scatterer with Born coefficients `c₀ = η`, `c₁ = gη²`, `c₂ = g²η³` is the
geometric series `∑ η (gη)ⁿ`. Its `[1/1]` Padé approximant at `t = 1`,
`pade11 c₀ c₁ c₂ = c₀ + c₁² / (c₁ - c₂)`, built from those three terms only, is **exactly**
`η / (1 - gη)` whenever `gη ≠ 1`, including the regime `‖gη‖ ≥ 1` where the Born series
diverges.

## Main definitions

* `pade11`: the `[1/1]` Padé value `c₀ + c₁² / (c₁ - c₂)`.
* `padeNum`, `padeDen`, `padeRat`: the `[1/1]` Padé rational function `(a₀ + a₁ t) / (1 + b₁ t)`
  with `b₁ = -c₂/c₁`, `a₀ = c₀`, `a₁ = c₁ - c₀c₂/c₁`.
* `padeStabConst`: the explicit stability constant `3/2 + 4(a/c) + 4(a/c)²`.
* `eigenBornTerm`, `padeField`: Born field terms and their `[1/1]` Padé value per
  eigencomponent of a diagonalizable finite-rank coupling `G = P · diag λ · Q`.
* `scalarBornSystem`: the scalar `LippmannSchwingerSystem` (from `InverseBornSeries`) with
  `G(η) u = gηu`, `M(η) u = ηu`, `u₀ = 1`.

## Main results

* `padeDen_mul_series_sub_num`, `padeRat_one`: `padeRat` matches the series to order `t²`, and
  its value at `t = 1` is `pade11`.
* `pade11_geometric`, `padeRat_geometric`, `pade11_born`: exactness on geometric data; at
  `gη = 1` the formula gives `η`, not `η/0 = 0` (`pade11_geometric_resonance`).
* `born_partial_sum_error`: the `N`-term Born truncation error is `η (gη)ᴺ / (1 - gη)`.
* `hasSum_born`, `not_summable_born`, `pade11_born_continuation`: Born converges to
  `η/(1-gη)` for `‖gη‖ < 1`, diverges for `‖gη‖ ≥ 1`, and Padé is exact for `‖gη‖ > 1`.
* `pade11_stability`: if `cmin ≤ ‖c₁ - c₂‖` and every coefficient is perturbed by at most
  `ε ≤ cmin/4`, the Padé value moves by at most `padeStabConst cmin ‖c₁‖ * ε`;
  `pade11_stability_sharp` shows the `(a/cmin)²` growth is attained.
* `padeField_eq`, `padeField_solves_diag`, `padeField_unique`, `eigenBornTerm_eq`,
  `padeResolvent_solves`: per eigencomponent of a diagonalizable `G`, Padé of the Born field
  terms is the exact Lippmann–Schwinger solution `(1 - ηG)⁻¹ u₀`.
* `componentwise_pade_not_resolvent`: componentwise Padé in a non-eigen basis is **not** the
  resolvent, even where the Born series converges.
* `pade11_scalarSystem_eq_forwardMap`, `scalarSystem_born_not_summable`: link to
  `InverseBornSeries.LippmannSchwingerSystem`.

## Scope

Scalar and finite-rank (matrix) models only; the `3D` in the name refers to the Track Y
setting, whose Born coefficients enter here as scalars or eigencomponents.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D

open Filter Topology Matrix
open MathlibExt.Analysis.Scattering.InverseBornSeries

/-! ### Section 1: the `[1/1]` Padé approximant -/

section Algebra

variable {K : Type*} [Field K]

/-- The `[1/1]` Padé value at `t = 1` of a series with coefficients `c₀, c₁, c₂, …`. -/
def pade11 (c₀ c₁ c₂ : K) : K := c₀ + c₁ ^ 2 / (c₁ - c₂)

/-- Numerator `a₀ + a₁ t` of the `[1/1]` Padé approximant. -/
def padeNum (c₀ c₁ c₂ t : K) : K := c₀ + (c₁ - c₀ * c₂ / c₁) * t

/-- Denominator `1 + b₁ t`, `b₁ = -c₂/c₁`, of the `[1/1]` Padé approximant. -/
def padeDen (c₁ c₂ t : K) : K := 1 - c₂ / c₁ * t

/-- The `[1/1]` Padé rational function. -/
def padeRat (c₀ c₁ c₂ t : K) : K := padeNum c₀ c₁ c₂ t / padeDen c₁ c₂ t

/-- Padé matching condition: `(1 + b₁t)(c₀ + c₁t + c₂t²) - (a₀ + a₁t)` is `O(t³)`. -/
theorem padeDen_mul_series_sub_num (c₀ c₁ c₂ t : K) (h₁ : c₁ ≠ 0) :
    padeDen c₁ c₂ t * (c₀ + c₁ * t + c₂ * t ^ 2) - padeNum c₀ c₁ c₂ t =
      -(c₂ ^ 2 / c₁) * t ^ 3 := by
  unfold padeDen padeNum
  field_simp
  ring

/-- The Padé rational function at `t = 1` is `pade11`. -/
theorem padeRat_one (c₀ c₁ c₂ : K) (h₁ : c₁ ≠ 0) (h : c₁ ≠ c₂) :
    padeRat c₀ c₁ c₂ 1 = pade11 c₀ c₁ c₂ := by
  have hD : c₁ - c₂ ≠ 0 := sub_ne_zero.mpr h
  have hden : padeDen c₁ c₂ 1 = (c₁ - c₂) / c₁ := by
    unfold padeDen; field_simp
  unfold padeRat pade11
  rw [hden, padeNum]
  field_simp
  ring

/-- Exactness on geometric data: `pade11 a (ax) (ax²) = a / (1 - x)` for `x ≠ 1`. -/
theorem pade11_geometric (a x : K) (hx : x ≠ 1) :
    pade11 a (a * x) (a * x ^ 2) = a / (1 - x) := by
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  by_cases ha : a = 0
  · simp [pade11, ha]
  by_cases h0 : x = 0
  · simp [pade11, h0]
  unfold pade11
  rw [show a * x - a * x ^ 2 = a * x * (1 - x) by ring]
  field_simp
  ring

/-- The full Padé rational function reproduces the geometric generating function. -/
theorem padeRat_geometric (a x t : K) (ha : a ≠ 0) (hx : x ≠ 0) :
    padeRat a (a * x) (a * x ^ 2) t = a / (1 - x * t) := by
  unfold padeRat padeNum padeDen
  have h1 : a * x ^ 2 / (a * x) = x := by field_simp
  have h2 : a * (a * x ^ 2) / (a * x) = a * x := by field_simp
  rw [h1, h2, sub_self, zero_mul, add_zero]

/-- At resonance `x = 1` the Padé value is `a`, while `a / (1 - 1) = 0` in Lean. -/
theorem pade11_geometric_resonance (a : K) :
    pade11 a (a * 1) (a * 1 ^ 2) = a ∧ a / (1 - 1) = 0 := by
  simp [pade11]

/-- **Born summation**: with `c₀ = η`, `c₁ = gη²`, `c₂ = g²η³`, `[1/1]` Padé is
`η / (1 - gη)` exactly whenever `gη ≠ 1`. -/
theorem pade11_born (η g : K) (h : g * η ≠ 1) :
    pade11 η (g * η ^ 2) (g ^ 2 * η ^ 3) = η / (1 - g * η) := by
  have e1 : g * η ^ 2 = η * (g * η) := by ring
  have e2 : g ^ 2 * η ^ 3 = η * (g * η) ^ 2 := by ring
  rw [e1, e2]
  exact pade11_geometric η (g * η) h

/-- The `N`-term Born truncation error: `η/(1-x) - ∑_{n<N} η xⁿ = η xᴺ/(1-x)`. -/
theorem born_partial_sum_error (η x : K) (hx : x ≠ 1) (N : ℕ) :
    η / (1 - x) - ∑ n ∈ Finset.range N, η * x ^ n = η * x ^ N / (1 - x) := by
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
  have h2 : x - 1 ≠ 0 := sub_ne_zero.mpr hx
  rw [← Finset.mul_sum, geom_sum_eq hx]
  field_simp
  ring

end Algebra

/-! ### Section 2: convergence and divergence of the Born series -/

section Analytic

variable {𝕜 : Type*} [RCLike 𝕜]

/-- For `‖gη‖ < 1` the Born series sums to `η / (1 - gη)`. -/
theorem hasSum_born (η g : 𝕜) (h : ‖g * η‖ < 1) :
    HasSum (fun n : ℕ => η * (g * η) ^ n) (η / (1 - g * η)) := by
  rw [div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one h).mul_left η

/-- For `‖gη‖ ≥ 1` and `η ≠ 0` the Born series diverges. -/
theorem not_summable_born (η g : 𝕜) (hη : η ≠ 0) (h : 1 ≤ ‖g * η‖) :
    ¬ Summable (fun n : ℕ => η * (g * η) ^ n) := by
  intro hs
  have ht := (hs.tendsto_atTop_zero).norm
  rw [norm_zero] at ht
  have hpos : 0 < ‖η‖ := norm_pos_iff.mpr hη
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hpos)).exists
  have hge : ‖η‖ ≤ ‖η * (g * η) ^ n‖ := by
    rw [norm_mul, norm_pow]
    exact le_mul_of_one_le_right hpos.le (one_le_pow₀ h)
  linarith

/-- **Analytic continuation**: for `‖gη‖ > 1` the Born series diverges, yet `[1/1]` Padé of
its first three terms equals `η / (1 - gη)`. -/
theorem pade11_born_continuation (η g : 𝕜) (hη : η ≠ 0) (h : 1 < ‖g * η‖) :
    pade11 η (g * η ^ 2) (g ^ 2 * η ^ 3) = η / (1 - g * η) ∧
      ¬ Summable (fun n : ℕ => η * (g * η) ^ n) := by
  have hne : g * η ≠ 1 := by
    intro h1; rw [h1, norm_one] at h; exact lt_irrefl _ h
  exact ⟨pade11_born η g hne, not_summable_born η g hη h.le⟩

end Analytic

/-! ### Section 3: stability -/

section Stability

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Explicit stability constant `3/2 + 4(a/c) + 4(a/c)²`. -/
noncomputable def padeStabConst (cmin a : ℝ) : ℝ := 3 / 2 + 4 * (a / cmin) + 4 * (a / cmin) ^ 2

/-- **Stability**: if `cmin ≤ ‖c₁ - c₂‖` and each coefficient is perturbed by at most
`ε ≤ cmin / 4`, then `‖pade11 d - pade11 c‖ ≤ padeStabConst cmin ‖c₁‖ * ε`. -/
theorem pade11_stability {c₀ c₁ c₂ d₀ d₁ d₂ : 𝕜} {cmin ε : ℝ} (hc : 0 < cmin)
    (hD : cmin ≤ ‖c₁ - c₂‖) (hε : 0 ≤ ε) (hε4 : 4 * ε ≤ cmin)
    (h₀ : ‖d₀ - c₀‖ ≤ ε) (h₁ : ‖d₁ - c₁‖ ≤ ε) (h₂ : ‖d₂ - c₂‖ ≤ ε) :
    ‖pade11 d₀ d₁ d₂ - pade11 c₀ c₁ c₂‖ ≤ padeStabConst cmin ‖c₁‖ * ε := by
  set D := c₁ - c₂ with hDdef
  set D' := d₁ - d₂ with hD'def
  set a := ‖c₁‖ with ha
  have hn : cmin ≤ ‖D‖ := hD
  have hDD : ‖D' - D‖ ≤ 2 * ε := by
    have : D' - D = (d₁ - c₁) - (d₂ - c₂) := by rw [hDdef, hD'def]; ring
    rw [this]
    calc ‖(d₁ - c₁) - (d₂ - c₂)‖ ≤ ‖d₁ - c₁‖ + ‖d₂ - c₂‖ := norm_sub_le _ _
      _ ≤ 2 * ε := by linarith
  have hn' : cmin / 2 ≤ ‖D'‖ := by
    have := norm_sub_norm_le D D'
    have h' : ‖D - D'‖ ≤ 2 * ε := by rw [norm_sub_rev]; exact hDD
    linarith
  have hDpos : 0 < ‖D‖ := lt_of_lt_of_le hc hn
  have hD'pos : 0 < ‖D'‖ := lt_of_lt_of_le (by linarith) hn'
  have hD0 : D ≠ 0 := norm_pos_iff.mp hDpos
  have hD'0 : D' ≠ 0 := norm_pos_iff.mp hD'pos
  -- the quotient difference
  set num := (d₁ - c₁) * (d₁ + c₁) * D - c₁ ^ 2 * (D' - D) with hnum
  have hq : d₁ ^ 2 / D' - c₁ ^ 2 / D = num / (D * D') := by
    rw [hnum]; field_simp; ring
  have hsplit : pade11 d₀ d₁ d₂ - pade11 c₀ c₁ c₂ = (d₀ - c₀) + num / (D * D') := by
    unfold pade11; rw [← hD'def, ← hDdef, ← hq]; ring
  have hd1 : ‖d₁ + c₁‖ ≤ 2 * a + ε := by
    have : d₁ + c₁ = (d₁ - c₁) + 2 * c₁ := by ring
    rw [this]
    calc ‖(d₁ - c₁) + 2 * c₁‖ ≤ ‖d₁ - c₁‖ + ‖(2 : 𝕜) * c₁‖ := norm_add_le _ _
      _ = ‖d₁ - c₁‖ + 2 * a := by rw [norm_mul, RCLike.norm_ofNat]
      _ ≤ 2 * a + ε := by linarith
  have hnumle : ‖num‖ ≤ ε * (2 * a + ε) * ‖D‖ + a ^ 2 * (2 * ε) := by
    rw [hnum]
    calc ‖(d₁ - c₁) * (d₁ + c₁) * D - c₁ ^ 2 * (D' - D)‖
        ≤ ‖(d₁ - c₁) * (d₁ + c₁) * D‖ + ‖c₁ ^ 2 * (D' - D)‖ := norm_sub_le _ _
      _ = ‖d₁ - c₁‖ * ‖d₁ + c₁‖ * ‖D‖ + a ^ 2 * ‖D' - D‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_pow]
      _ ≤ ε * (2 * a + ε) * ‖D‖ + a ^ 2 * (2 * ε) := by
          gcongr
  have ha0 : 0 ≤ a := norm_nonneg _
  set T := ε / 2 + 4 * (a / cmin) * ε + 4 * (a / cmin) ^ 2 * ε with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  have hTid : T * (‖D‖ * (cmin / 2)) =
      ‖D‖ * ε * cmin / 4 + 2 * a * ε * ‖D‖ + 2 * a ^ 2 * ε * (‖D‖ / cmin) := by
    rw [hT]; field_simp; ring
  have hratio : 1 ≤ ‖D‖ / cmin := by rw [le_div_iff₀ hc]; linarith
  have hkey : ‖num‖ ≤ T * (‖D‖ * ‖D'‖) := by
    calc ‖num‖ ≤ ε * (2 * a + ε) * ‖D‖ + a ^ 2 * (2 * ε) := hnumle
      _ ≤ ‖D‖ * ε * cmin / 4 + 2 * a * ε * ‖D‖ + 2 * a ^ 2 * ε * (‖D‖ / cmin) := by
          have e1 : ε * ε * ‖D‖ ≤ ‖D‖ * ε * cmin / 4 := by
            have : ε * ‖D‖ * ε ≤ ε * ‖D‖ * (cmin / 4) := by
              apply mul_le_mul_of_nonneg_left (by linarith); positivity
            nlinarith
          have e2 : 2 * a ^ 2 * ε ≤ 2 * a ^ 2 * ε * (‖D‖ / cmin) := by
            apply le_mul_of_one_le_right (by positivity) hratio
          nlinarith
      _ = T * (‖D‖ * (cmin / 2)) := hTid.symm
      _ ≤ T * (‖D‖ * ‖D'‖) := by gcongr
  have hfrac : ‖num / (D * D')‖ ≤ T := by
    rw [norm_div, norm_mul, div_le_iff₀ (mul_pos hDpos hD'pos)]
    exact hkey
  rw [hsplit]
  calc ‖(d₀ - c₀) + num / (D * D')‖ ≤ ‖d₀ - c₀‖ + ‖num / (D * D')‖ := norm_add_le _ _
    _ ≤ ε + T := add_le_add h₀ hfrac
    _ = padeStabConst cmin a * ε := by rw [hT, padeStabConst]; ring

/-- **Sharpness** of the quadratic term: moving `c₂` by `ε` towards `c₁` changes the Padé value
by `a²ε / (cmin (cmin - ε)) ≥ (a/cmin)² ε`. -/
theorem pade11_stability_sharp (a cmin ε : ℝ) (hc : 0 < cmin) (hε : 0 ≤ ε) (hεc : ε < cmin) :
    pade11 0 a (a - cmin + ε) - pade11 0 a (a - cmin) = a ^ 2 * ε / (cmin * (cmin - ε)) ∧
      (a / cmin) ^ 2 * ε ≤ pade11 0 a (a - cmin + ε) - pade11 0 a (a - cmin) := by
  have h1 : cmin - ε ≠ 0 := by linarith
  have hc0 : cmin ≠ 0 := hc.ne'
  have heq : pade11 0 a (a - cmin + ε) - pade11 0 a (a - cmin) =
      a ^ 2 * ε / (cmin * (cmin - ε)) := by
    unfold pade11
    rw [show a - (a - cmin + ε) = cmin - ε by ring, show a - (a - cmin) = cmin by ring]
    field_simp
    ring
  refine ⟨heq, ?_⟩
  rw [heq, div_pow, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity)
    (mul_pos hc (by linarith))]
  have : 0 ≤ a ^ 2 * ε := by positivity
  nlinarith [mul_nonneg this hc.le, mul_nonneg this hε]

end Stability

/-! ### Section 4: diagonalizable finite-rank coupling, per eigencomponent -/

section Eigen

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

/-- Born field terms in eigen-coordinates: `((ηλᵢ)ᵏ wᵢ)ᵢ`. -/
def eigenBornTerm (lam : n → K) (η : K) (w : n → K) (k : ℕ) : n → K :=
  fun i => (η * lam i) ^ k * w i

/-- Padé of the first three Born field terms, per eigencomponent. -/
def padeField (lam : n → K) (η : K) (w : n → K) : n → K :=
  fun i => pade11 (eigenBornTerm lam η w 0 i) (eigenBornTerm lam η w 1 i)
    (eigenBornTerm lam η w 2 i)

omit [Fintype n] [DecidableEq n] in
theorem padeField_eq (lam : n → K) (η : K) (w : n → K) (h : ∀ i, η * lam i ≠ 1) :
    padeField lam η w = fun i => w i / (1 - η * lam i) := by
  funext i
  have := pade11_geometric (w i) (η * lam i) (h i)
  simp only [padeField, eigenBornTerm, pow_zero, one_mul, pow_one]
  rw [← this]
  congr 1 <;> ring

/-- Per eigencomponent, Padé solves the diagonal Lippmann–Schwinger equation `u - η Λ u = w`. -/
theorem padeField_solves_diag (lam : n → K) (η : K) (w : n → K) (h : ∀ i, η * lam i ≠ 1) :
    padeField lam η w - η • (diagonal lam *ᵥ padeField lam η w) = w := by
  rw [padeField_eq lam η w h]
  funext i
  have h1 : 1 - η * lam i ≠ 0 := sub_ne_zero.mpr (Ne.symm (h i))
  simp only [Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul]
  field_simp

/-- The diagonal Lippmann–Schwinger solution is unique, hence equal to the Padé field. -/
theorem padeField_unique (lam : n → K) (η : K) (w u : n → K) (h : ∀ i, η * lam i ≠ 1)
    (hu : u - η • (diagonal lam *ᵥ u) = w) : u = padeField lam η w := by
  rw [padeField_eq lam η w h]
  funext i
  have h1 : 1 - η * lam i ≠ 0 := sub_ne_zero.mpr (Ne.symm (h i))
  have hi := congrFun hu i
  simp only [Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul] at hi
  rw [eq_div_iff h1, ← hi]
  ring

/-- `(P D Q)ᵏ = P Dᵏ Q` whenever `Q P = P Q = 1`. -/
theorem matrix_conj_pow (P Q D : Matrix n n K) (hQP : Q * P = 1) (hPQ : P * Q = 1) (k : ℕ) :
    (P * D * Q) ^ k = P * D ^ k * Q := by
  induction k with
  | zero => simp [hPQ]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc P * D ^ k * Q * (P * D * Q) = P * D ^ k * (Q * P) * D * Q := by
          simp only [Matrix.mul_assoc]
      _ = P * (D ^ k * D) * Q := by rw [hQP, Matrix.mul_one, Matrix.mul_assoc P]

/-- Eigen-coordinates of the Born field terms `(ηG)ᵏ u₀` of `G = P · diag λ · Q`. -/
theorem eigenBornTerm_eq (P Q : Matrix n n K) (lam : n → K) (η : K) (u₀ : n → K)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (k : ℕ) :
    Q *ᵥ ((η • (P * diagonal lam * Q)) ^ k *ᵥ u₀) = eigenBornTerm lam η (Q *ᵥ u₀) k := by
  have hs : η • (P * diagonal lam * Q) = P * diagonal (fun i => η * lam i) * Q := by
    rw [← Matrix.smul_mul, ← Matrix.mul_smul, ← diagonal_smul]
    rfl
  rw [hs, matrix_conj_pow P Q _ hQP hPQ, diagonal_pow, mulVec_mulVec, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, hQP, Matrix.one_mul, ← mulVec_mulVec]
  funext i
  rw [mulVec_diagonal]
  simp [eigenBornTerm]

/-- The Padé resolvent: back-transform of the per-eigencomponent Padé field. -/
def padeResolvent (P Q : Matrix n n K) (lam : n → K) (η : K) (u₀ : n → K) : n → K :=
  P *ᵥ padeField lam η (Q *ᵥ u₀)

/-- **Operator version**: for diagonalizable `G = P · diag λ · Q` with `ηλᵢ ≠ 1`, the
per-eigencomponent Padé field solves `u - η G u = u₀` exactly. -/
theorem padeResolvent_solves (P Q : Matrix n n K) (lam : n → K) (η : K) (u₀ : n → K)
    (hQP : Q * P = 1) (hPQ : P * Q = 1) (h : ∀ i, η * lam i ≠ 1) :
    padeResolvent P Q lam η u₀ - η • ((P * diagonal lam * Q) *ᵥ padeResolvent P Q lam η u₀)
      = u₀ := by
  unfold padeResolvent
  set v := padeField lam η (Q *ᵥ u₀)
  have hG : (P * diagonal lam * Q) *ᵥ (P *ᵥ v) = P *ᵥ (diagonal lam *ᵥ v) := by
    rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hQP, Matrix.mul_one,
      ← mulVec_mulVec]
  rw [hG, ← mulVec_smul, ← mulVec_sub, padeField_solves_diag lam η _ h, mulVec_mulVec, hPQ,
    one_mulVec]

/-- The witness coupling `A = ηG = [[0, 1/2], [1/2, 0]]` (spectral radius `1/2`). -/
noncomputable def witnessA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 1 / 2, 0]

/-- The witness incident field `u₀ = (1, 0)`. -/
def witnessU : Fin 2 → ℝ := ![1, 0]

/-- Componentwise `[1/1]` Padé of the Born field terms `u₀, A u₀, A² u₀` in the standard basis. -/
noncomputable def componentwisePade (A : Matrix (Fin 2) (Fin 2) ℝ) (u₀ : Fin 2 → ℝ) :
    Fin 2 → ℝ :=
  fun i => pade11 (u₀ i) ((A *ᵥ u₀) i) ((A *ᵥ (A *ᵥ u₀)) i)

/-- **Obstruction**: componentwise `[1/1]` Padé of the Born field terms in a non-eigen basis is
not the resolvent, although the Born series converges: it gives `(1, 1/2)`, while the
Lippmann–Schwinger solution of `u - A u = u₀` is `(4/3, 2/3)`. -/
theorem componentwise_pade_not_resolvent :
    componentwisePade witnessA witnessU = ![1, 1 / 2] ∧
      componentwisePade witnessA witnessU - witnessA *ᵥ componentwisePade witnessA witnessU
        ≠ witnessU ∧
      ![4 / 3, 2 / 3] - witnessA *ᵥ ![4 / 3, 2 / 3] = witnessU := by
  have hv : componentwisePade witnessA witnessU = ![1, 1 / 2] := by
    funext i
    fin_cases i
    · simp [componentwisePade, witnessA, witnessU, pade11, mulVec, dotProduct,
        Fin.sum_univ_two]
    · simp [componentwisePade, witnessA, witnessU, pade11, mulVec, dotProduct,
        Fin.sum_univ_two]
      norm_num
  refine ⟨hv, ?_, ?_⟩
  · rw [hv]
    intro h
    have h0 := congrFun h 0
    simp [witnessA, witnessU] at h0
  · funext i
    fin_cases i <;> simp [witnessA, witnessU] <;> norm_num

end Eigen

/-! ### Section 5: link to `InverseBornSeries` -/

section Link

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Scalar Lippmann–Schwinger system: `G(η) u = g η u`, `M(η) u = η u`, `u₀ = 1`. -/
noncomputable def scalarBornSystem (g : 𝕜) : LippmannSchwingerSystem 𝕜 𝕜 𝕜 𝕜 where
  G := g • ContinuousLinearMap.mul 𝕜 𝕜
  M := ContinuousLinearMap.mul 𝕜 𝕜
  u₀ := 1

theorem scalarBornSystem_bornFieldTerm (g η : 𝕜) (k : ℕ) :
    (scalarBornSystem g).bornFieldTerm k η = (g * η) ^ k := by
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [LippmannSchwingerSystem.bornFieldTerm_succ, ih, pow_succ]
    simp [scalarBornSystem]
    ring

theorem scalarBornSystem_bornTerm (g η : 𝕜) (k : ℕ) :
    (scalarBornSystem g).bornTerm k η = η * (g * η) ^ k := by
  rw [LippmannSchwingerSystem.bornTerm, scalarBornSystem_bornFieldTerm]
  rfl

/-- The first three Born terms are the brief's `c₀ = η`, `c₁ = gη²`, `c₂ = g²η³`. -/
theorem scalarBornSystem_coeffs (g η : 𝕜) :
    (scalarBornSystem g).bornTerm 0 η = η ∧ (scalarBornSystem g).bornTerm 1 η = g * η ^ 2 ∧
      (scalarBornSystem g).bornTerm 2 η = g ^ 2 * η ^ 3 := by
  simp only [scalarBornSystem_bornTerm]
  refine ⟨by ring, by ring, by ring⟩

theorem pade11_scalarSystem (g η : 𝕜) (h : g * η ≠ 1) :
    pade11 ((scalarBornSystem g).bornTerm 0 η) ((scalarBornSystem g).bornTerm 1 η)
      ((scalarBornSystem g).bornTerm 2 η) = η / (1 - g * η) := by
  obtain ⟨h0, h1, h2⟩ := scalarBornSystem_coeffs g η
  rw [h0, h1, h2]
  exact pade11_born η g h

theorem scalarBornSystem_forwardMap (g η : 𝕜) (h : ‖g * η‖ < 1) :
    (scalarBornSystem g).forwardMap η = η / (1 - g * η) := by
  have ht : (scalarBornSystem g).totalField η = (1 - g * η)⁻¹ := by
    unfold LippmannSchwingerSystem.totalField
    simp only [scalarBornSystem_bornFieldTerm]
    exact tsum_geometric_of_norm_lt_one h
  unfold LippmannSchwingerSystem.forwardMap
  rw [ht, div_eq_mul_inv]
  rfl

/-- In the convergent regime, Padé of three Born terms equals the exact forward map of
`InverseBornSeries`. -/
theorem pade11_scalarSystem_eq_forwardMap (g η : 𝕜) (h : ‖g * η‖ < 1) :
    pade11 ((scalarBornSystem g).bornTerm 0 η) ((scalarBornSystem g).bornTerm 1 η)
      ((scalarBornSystem g).bornTerm 2 η) = (scalarBornSystem g).forwardMap η := by
  have hne : g * η ≠ 1 := by
    intro h1; rw [h1, norm_one] at h; exact lt_irrefl _ h
  rw [pade11_scalarSystem g η hne, scalarBornSystem_forwardMap g η h]

/-- Outside the convergent regime, the Born series of the system diverges. -/
theorem scalarSystem_born_not_summable (g η : 𝕜) (hη : η ≠ 0) (h : 1 ≤ ‖g * η‖) :
    ¬ Summable (fun k : ℕ => (scalarBornSystem g).bornTerm k η) := by
  simp only [scalarBornSystem_bornTerm]
  exact not_summable_born η g hη h

end Link

end MathlibExt.Analysis.Scattering.PadeApproximantBornSummation3D
