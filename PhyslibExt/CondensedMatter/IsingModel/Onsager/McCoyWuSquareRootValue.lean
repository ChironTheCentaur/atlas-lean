/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.McCoyWuToeplitzLimit
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.SymbolDet
public import PhyslibExt.CondensedMatter.IsingModel.Onsager.KWDetLimit
public import MathlibExt.Analysis.SpecialFunctions.IntegralInvAddMulCos

/-!

# The Montroll–Potts–Ward value of the McCoy–Wu square root

PR #74 (`McCoyWuToeplitzLimit`) reduces the McCoy–Wu Toeplitz identity to determinant asymptotics
(`TorusSectorSquareLimit β N q`) plus the algebraic `Prop` `McCoyWuSquareRootValue β N q`: the
normalised polynomial square root of `q` takes the value `D_N(φ_β)` at `s = x⁻¹`. This file fixes
`q` as the infinite-volume defect determinant and **proves** `McCoyWuSquareRootValue` for it, for
every `N` and every `β > β_c`, with no hypothesis.

## i. Overview

Let `x = tanh β` and `M(θ₁, θ₂)` the `4 × 4` Kac–Ward symbol (`ons_KWsymbolMat`). The row
resolvent symbol is `H_{μν}(θ₁) = (2π)⁻¹ ∫₀^{2π} M(θ₁, θ₂)⁻¹_{μν} dθ₂`. On the `2N` defect darts of
the row path (east darts `(k, 0)` at site `k`, west darts `(k, 1)` at site `k + 1`) the
infinite-volume resolvent is `R_∞(i, j) = Ĥ_{μ_i μ_j}(site i - site j)` (`mwDefectResolvent`). The
limit of the twisted determinant ratios is `q(s) = det (s - (s - x) R_∞|_{defect})`
(`mwDefectDet`).

* **The inverse symbol on a row.** `det M = A(θ₁) - B cos θ₂` with
  `A = (1 + x²)² - 2x(1 - x²) cos θ₁`, `B = 2x(1 - x²)`, `0 < B < A` above `β_c`
  (`det_mwSymbol`, `mw_AB`). Columns `0` and `2` of the adjugate are explicit (`mw_mulVec_col0`,
  `mw_mulVec_col2`, checked by `linear_combination`).
* **Integrating out `θ₂`.** The diagonal entries are `(a - 2x cos θ₂)/(A - B cos θ₂)`, the east-west
  ones `c sin θ₂/(A - B cos θ₂)`; with `∫ dθ/(A - B cos θ) = 2π/√(A² - B²)` the odd ones vanish
  (`mwRowSymbol_zero_two`, `mwRowSymbol_two_zero`) and the even ones have the closed form `mwH`.
* **Block structure.** Hence `R_∞|_{defect} = T_N(H_{WW})ᵀ ⊕ T_N(H_{WW})`, using
  `H_{EE}(θ) = H_{WW}(-θ)` and reflection of Fourier coefficients, so
  `q(s) = P_N(s)²` with `P_N(s) = det (s - (s - x) T_N(H_{WW}))` (`mwDefectDet_eq_sq`), a polynomial
  of degree `≤ N` with `P_N(x) = x^N`.
* **The MPW evaluation.** `x⁻¹ - (x⁻¹ - x) H_{WW}(θ) = φ_β(θ)` (`yangSymbol_eq_rowSymbol`):
  `A² - B² = x²(1 + x)⁴ |1 - α₁e^{iθ}|² |1 - α₂e^{-iθ}|²`, the numerator factors as
  `x(1 + x)²(1 - α₁e^{iθ})(1 - α₂e^{-iθ})`, and `w/|w| = exp ((log w - log w̄)/2)`. So
  `P_N(x⁻¹) = D_N(φ_β)` (`eval_mwSqrtPoly_inv`), and uniqueness of normalised square roots (#74)
  gives `mcCoyWuSquareRootValue_mwDefectDet`.

With this, the lattice magnetization `= Yang` above `β_c` rests only on
`TorusRowThermodynamicLimit β` and `∀ N, TorusSectorSquareLimit β N (mwDefectDet β N)`
(`ising2D_magnetization_eq_yang_of_defectLimit`).

## ii. Table of contents

- A. The infinite-volume defect determinant
- B. The parameters above `β_c`
- C. The symbol: determinant and the four entries of the inverse on a row
- D. Integrating out `θ₂`
- E. The row symbols in closed form
- F. At `s = x⁻¹` the west-west symbol is McCoy–Wu's `φ_β`
- G. Fourier coefficients: reflection, linearity, periodicity
- H. The defect determinant is a square, and its root is a Toeplitz determinant
- I. The Montroll–Potts–Ward value

## iii. References

- E. W. Montroll, R. B. Potts and J. C. Ward, *Correlations and spontaneous magnetization of the
  two-dimensional Ising model*, J. Math. Phys. 4 (1963) 308-322
- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard (1973), Ch. XI

-/

@[expose] public section

namespace StatMech.Onsager

open Finset Filter Topology Polynomial Complex MathlibExt.Analysis.SpecialFunctions

/-! ## A. The infinite-volume defect determinant -/

/-- The `4 × 4` Kac–Ward symbol `M(θ₁, θ₂)` of `1 - Λ` at `x = tanh β`, `z_j = e^{i θ_j}`. -/
noncomputable def mwSymbol (β θ₁ θ₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ons_KWsymbolMat (Real.tanh β) ons_turnRoot (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I))

/-- The row symbol `H_{μν}(θ₁) = (2π)⁻¹ ∫₀^{2π} M(θ₁, θ₂)⁻¹_{μν} dθ₂`: its Fourier coefficients
are the entries of the infinite-volume resolvent `(1 - Λ)⁻¹` between darts on one row,
`R_∞((n, 0, μ), (0, 0, ν)) = (2π)⁻¹ ∫₀^{2π} e^{-i n θ₁} H_{μν}(θ₁) dθ₁`. -/
noncomputable def mwRowSymbol (β : ℝ) (μ ν : Fin 4) (θ₁ : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ θ₂ in (0 : ℝ)..2 * Real.pi, (mwSymbol β θ₁ θ₂)⁻¹ μ ν

/-- The direction of a defect dart: `0` (east) for `e = 0`, `2` (west) for `e = 1`. -/
def mwDefectDir (e : Fin 2) : Fin 4 := if e = 0 then 0 else 2

/-- The row site of a defect dart: `(k, 0)` starts at site `k` going east, `(k, 1)` starts at
site `k + 1` going west; both lie on the edge `{k, k + 1}` of the row path `γ_N`. -/
def mwDefectSite {N : ℕ} (i : Fin N × Fin 2) : ℤ := (i.1 : ℤ) + (i.2 : ℤ)

/-- The infinite-volume resolvent `R_∞ = (1 - Λ)⁻¹` restricted to the `2N` defect darts. -/
noncomputable def mwDefectResolvent (β : ℝ) (N : ℕ) :
    Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ :=
  fun i j => circleFourierCoeff (mwRowSymbol β (mwDefectDir i.2) (mwDefectDir j.2))
    (mwDefectSite i - mwDefectSite j)

/-- The infinite-volume defect determinant `q(s) = det (s - (s - x) R_∞|_{defect})`, the expected
limit of `x^{2N} det ((1 - R Δ_s)|_{defect})` (`TorusSectorSquareLimit`). -/
noncomputable def mwDefectDet (β : ℝ) (N : ℕ) (s : ℝ) : ℂ :=
  ((s : ℂ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) -
    ((s - Real.tanh β : ℝ) : ℂ) • mwDefectResolvent β N).det

/-! ## B. The parameters above `β_c` -/

section Params

variable {β : ℝ}

/-- `x = tanh β` lies in `(√2 - 1, 1)` above `β_c`: `0 < x < 1` and `x² + 2x - 1 > 0`. -/
lemma mw_tanh_bounds (hβ : ons_betaC < β) :
    0 < Real.tanh β ∧ Real.tanh β < 1 ∧ 0 < Real.tanh β ^ 2 + 2 * Real.tanh β - 1 := by
  have hx0 := tanh_pos_of_pos (ons_betaC_pos.trans hβ)
  have hx1 := Real.tanh_lt_one β
  refine ⟨hx0, hx1, ?_⟩
  have P := yangParams_of_lt hβ
  have ht := yangT_pos β
  have hz : yangZ β = Real.tanh β := yangZ_eq_tanh β
  have htz : yangT β * (1 - Real.tanh β) = 1 + Real.tanh β := by
    rw [← hz, yangZ]; field_simp; ring
  have h2 := P.a2_lt
  rw [yangA2, hz, div_lt_one (mul_pos hx0 ht)] at h2
  nlinarith

/-- `α₁ = x (1 - x)/(1 + x)` and `α₂ = (1 - x)/(x (1 + x))` with `x = tanh β`. -/
lemma mw_yangA_eq (hβ : 0 < β) :
    yangA1 β = Real.tanh β * (1 - Real.tanh β) / (1 + Real.tanh β) ∧
      yangA2 β = (1 - Real.tanh β) / (Real.tanh β * (1 + Real.tanh β)) := by
  have hx0 := tanh_pos_of_pos hβ
  have hx1 := Real.tanh_lt_one β
  have ht := yangT_pos β
  have hz : yangZ β = Real.tanh β := yangZ_eq_tanh β
  have htz : yangT β = (1 + Real.tanh β) / (1 - Real.tanh β) := by
    rw [eq_div_iff (by linarith), ← hz, yangZ]; field_simp; ring
  constructor
  · rw [yangA1, hz, htz]; field_simp
  · rw [yangA2, hz, htz]; field_simp

end Params

/-! ## C. The symbol: determinant and the four entries of the inverse on a row -/

section Symbol

/-- The dispersion `A(θ₁) = (1 + x²)² - 2x (1 - x²) cos θ₁`. -/
noncomputable def mwA (x θ : ℝ) : ℝ := (1 + x ^ 2) ^ 2 - 2 * x * (1 - x ^ 2) * Real.cos θ

/-- `B = 2x (1 - x²)`, so that `det M(θ₁, θ₂) = A(θ₁) - B cos θ₂`. -/
noncomputable def mwB (x : ℝ) : ℝ := 2 * x * (1 - x ^ 2)

lemma mwA_neg (x θ : ℝ) : mwA x (-θ) = mwA x θ := by simp [mwA]

lemma det_mwSymbol (β θ₁ θ₂ : ℝ) :
    (mwSymbol β θ₁ θ₂).det =
      ((mwA (Real.tanh β) θ₁ - mwB (Real.tanh β) * Real.cos θ₂ : ℝ) : ℂ) := by
  have h := ons_symbol_det_cos (Real.tanh β) θ₁ θ₂
  rw [mwSymbol, mul_comm (θ₁ : ℂ) I, mul_comm (θ₂ : ℂ) I]
  unfold ons_turnRoot
  rw [h, mwA, mwB]
  push_cast
  ring

/-- `A - B cos θ₂ ≥ (x² + 2x - 1)² > 0` for `0 < x < 1`, `x² + 2x - 1 ≠ 0`. -/
lemma mw_det_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hxc : 0 < x ^ 2 + 2 * x - 1)
    (θ₁ θ₂ : ℝ) : 0 < mwA x θ₁ - mwB x * Real.cos θ₂ := by
  have hc1 := Real.cos_le_one θ₁
  have hc2 := Real.cos_le_one θ₂
  have hB : 0 ≤ 2 * x * (1 - x ^ 2) := by
    have : 0 ≤ 1 - x ^ 2 := by nlinarith
    positivity
  have key : mwA x θ₁ - mwB x * Real.cos θ₂ ≥ (x ^ 2 + 2 * x - 1) ^ 2 := by
    rw [mwA, mwB]
    nlinarith [mul_le_mul_of_nonneg_left hc1 hB, mul_le_mul_of_nonneg_left hc2 hB]
  have : 0 < (x ^ 2 + 2 * x - 1) ^ 2 := by positivity
  linarith

/-- Inverse entries from a solved column. -/
lemma mw_inv_apply_of_mulVec {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (hM : M.det ≠ 0) (v : n → ℂ) (ν : n) (h : M.mulVec v = Pi.single ν 1) (μ : n) :
    M⁻¹ μ ν = v μ := by
  have hU : IsUnit M.det := isUnit_iff_ne_zero.mpr hM
  have h1 : M⁻¹.mulVec (M.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hU, Matrix.one_mulVec]
  rw [h, Matrix.mulVec_single] at h1
  simpa using congrFun h1 μ

/-- Column `0` of the adjugate of the symbol (rows east, north, west, south). -/
noncomputable def mwCol0 (x ω z₁ z₂ : ℂ) : Fin 4 → ℂ :=
  ![z₁⁻¹ * x ^ 3 - z₁⁻¹ * x - z₂⁻¹ * x + x ^ 2 - x * z₂ + 1,
    -ω * x * (z₂⁻¹ * x ^ 2 + z₂⁻¹ * x * z₁ + x - z₁),
    I * x ^ 2 * z₁ * (-z₂⁻¹ + z₂),
    I * ω * x * (x ^ 2 * z₂ + x * z₁ * z₂ + x - z₁)]

/-- Column `2` of the adjugate of the symbol. -/
noncomputable def mwCol2 (x ω z₁ z₂ : ℂ) : Fin 4 → ℂ :=
  ![-I * z₁⁻¹ * x ^ 2 * (-z₂⁻¹ + z₂),
    I * ω * x * (z₁⁻¹ * z₂⁻¹ * x - z₁⁻¹ + z₂⁻¹ * x ^ 2 + x),
    -z₂⁻¹ * x + x ^ 3 * z₁ + x ^ 2 - x * z₁ - x * z₂ + 1,
    -ω * x * (z₁⁻¹ * x * z₂ - z₁⁻¹ + x ^ 2 * z₂ + x)]

/-- The symbol's determinant, as a Laurent polynomial. -/
noncomputable def mwDetZ (x z₁ z₂ : ℂ) : ℂ :=
  (1 + x ^ 2) ^ 2 - x * (1 - x ^ 2) * (z₁ + z₁⁻¹ + z₂ + z₂⁻¹)

lemma mw_mulVec_col0 (x ω z₁ z₂ : ℂ) (hω : ω ^ 2 = I) (h₁ : z₁ * z₁⁻¹ = 1)
    (h₂ : z₂ * z₂⁻¹ = 1) :
    (ons_KWsymbolMat x ω z₁ z₂).mulVec (mwCol0 x ω z₁ z₂) =
      mwDetZ x z₁ z₂ • Pi.single 0 1 := by
  have hI : I ^ 2 = -1 := I_sq
  ext μ
  fin_cases μ <;>
    simp [ons_KWsymbolMat, mwCol0, mwDetZ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · linear_combination (-I*x^2*(2*z₂⁻¹*x^2*z₂ + 2*z₂⁻¹*x*z₁*z₂ + z₂⁻¹*x - z₂⁻¹*z₁ + x*z₂
        - z₁*z₂)) * hω
      + (-x^2*(x - 1)*(x + 1)) * h₁ + (-2*I^2*x^3*(x + z₁)) * h₂
      + (-x^2*(z₂⁻¹*x - z₂⁻¹*z₁ + 2*x^2 + 2*x*z₁ + x*z₂ - z₁*z₂)) * hI
  · linear_combination (-ω*x^2*(I^2*z₂⁻¹*x - I^2*x*z₂ + x^2 - 1)) * h₁ + (ω*x^3*(x + z₁)) * h₂
      + (ω*x^3*(-z₂⁻¹ + z₂)) * hI
  · linear_combination (x^2*(I^2*z₂⁻¹*x^2*z₂ + I^2*z₂⁻¹*x*z₁*z₂ + I^2*z₂⁻¹*x - I^2*z₂⁻¹*z₁
        + z₂⁻¹*x^2*z₂ + z₂⁻¹*x*z₁*z₂ + x*z₂ - z₁*z₂)) * hω
      + (-I*x^3*(-z₂⁻¹ + z₂)) * h₁ + (I*x^3*(I^2 + 1)*(x + z₁)) * h₂
      + (I*x^2*(z₂⁻¹*x - z₂⁻¹*z₁ + x^2 + x*z₁)) * hI
  · linear_combination (I*ω*x^2*(z₂⁻¹*x + x^2 - x*z₂ - 1)) * h₁ + (-I*ω*x^3*(x + z₁)) * h₂

lemma mw_mulVec_col2 (x ω z₁ z₂ : ℂ) (hω : ω ^ 2 = I) (h₁ : z₁ * z₁⁻¹ = 1)
    (h₂ : z₂ * z₂⁻¹ = 1) :
    (ons_KWsymbolMat x ω z₁ z₂).mulVec (mwCol2 x ω z₁ z₂) =
      mwDetZ x z₁ z₂ • Pi.single 2 1 := by
  have hI : I ^ 2 = -1 := I_sq
  ext μ
  fin_cases μ <;>
    simp [ons_KWsymbolMat, mwCol2, mwDetZ, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · linear_combination (x^2*(I^2*z₁⁻¹*z₂⁻¹*x*z₂ - I^2*z₁⁻¹*z₂ + I^2*z₂⁻¹*x^2*z₂ + I^2*x*z₂
        + z₁⁻¹*z₂⁻¹*x*z₂ - z₁⁻¹*z₂⁻¹ + z₂⁻¹*x^2*z₂ + z₂⁻¹*x)) * hω
      + (I*x^3*(-z₂⁻¹ + z₂)) * h₁ + (I*x^3*(I^2 + 1)*(z₁⁻¹ + x)) * h₂
      + (I*x^2*(z₁⁻¹*x - z₁⁻¹*z₂ + x^2 + x*z₂)) * hI
  · linear_combination (I*ω*x^2*(-z₂⁻¹*x + x^2 + x*z₂ - 1)) * h₁ + (-I*ω*x^3*(z₁⁻¹ + x)) * h₂
  · linear_combination (-I*x^2*(2*z₁⁻¹*z₂⁻¹*x*z₂ - z₁⁻¹*z₂⁻¹ - z₁⁻¹*z₂ + 2*z₂⁻¹*x^2*z₂ + z₂⁻¹*x
        + x*z₂)) * hω
      + (-x^2*(x - 1)*(x + 1)) * h₁ + (-2*I^2*x^3*(z₁⁻¹ + x)) * h₂
      + (-x^2*(-z₁⁻¹*z₂⁻¹ + 2*z₁⁻¹*x - z₁⁻¹*z₂ + z₂⁻¹*x + 2*x^2 + x*z₂)) * hI
  · linear_combination (-ω*x^2*(-I^2*z₂⁻¹*x + I^2*x*z₂ + x^2 - 1)) * h₁ + (ω*x^3*(z₁⁻¹ + x)) * h₂
      + (-ω*x^3*(-z₂⁻¹ + z₂)) * hI

end Symbol

/-! ## D. Integrating out `θ₂` -/

section Integrals

/-- `√(A² - B²)`, the `θ₂`-average of `1/(A - B cos θ₂)` is `1/√(A² - B²)`. -/
noncomputable def mwS (x θ : ℝ) : ℝ := Real.sqrt (mwA x θ ^ 2 - mwB x ^ 2)

lemma mw_exp_add_inv (θ : ℝ) :
    Complex.exp (θ * I) + (Complex.exp (θ * I))⁻¹ = 2 * (Real.cos θ : ℂ) := by
  rw [← Complex.exp_neg, Complex.ofReal_cos, Complex.cos]
  ring_nf

lemma mw_exp_sub_inv (θ : ℝ) :
    Complex.exp (θ * I) - (Complex.exp (θ * I))⁻¹ = 2 * I * (Real.sin θ : ℂ) := by
  rw [← Complex.exp_neg, show -((θ : ℂ) * I) = (-(θ : ℂ)) * I by ring, Complex.exp_mul_I,
    Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
  ring

/-- **The `θ₂` integral.** For `0 < B < A`,
`∫₀^{2π} (a + b cos θ + c sin θ)/(A - B cos θ) dθ = 2π (a + b (A - S)/B)/S`, `S = √(A² - B²)`. -/
lemma mw_integral_trig {A B : ℝ} (hB : 0 < B) (hAB : B < A) (a b c : ℂ) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
        (a + b * Real.cos θ + c * Real.sin θ) / ((A - B * Real.cos θ : ℝ) : ℂ)) =
      a * ((2 * Real.pi / Real.sqrt (A ^ 2 - B ^ 2) : ℝ) : ℂ) +
        b * (((A * (2 * Real.pi / Real.sqrt (A ^ 2 - B ^ 2)) - 2 * Real.pi) / B : ℝ) : ℂ) := by
  have hpos : ∀ θ : ℝ, 0 < A - B * Real.cos θ := fun θ => by
    nlinarith [Real.cos_le_one θ, Real.neg_one_le_cos θ]
  have hne : ∀ θ : ℝ, A - B * Real.cos θ ≠ 0 := fun θ => (hpos θ).ne'
  set f0 : ℝ → ℝ := fun θ => 1 / (A - B * Real.cos θ) with hf0
  set fc : ℝ → ℝ := fun θ => Real.cos θ / (A - B * Real.cos θ) with hfc
  set fs : ℝ → ℝ := fun θ => Real.sin θ / (A - B * Real.cos θ) with hfs
  have hden : Continuous fun θ : ℝ => A - B * Real.cos θ := by fun_prop
  have c0 : Continuous f0 := continuous_const.div hden hne
  have cc : Continuous fc := Real.continuous_cos.div hden hne
  have cs : Continuous fs := Real.continuous_sin.div hden hne
  have hpt : (fun θ : ℝ => (a + b * Real.cos θ + c * Real.sin θ) / ((A - B * Real.cos θ : ℝ) : ℂ))
      = fun θ => a * (f0 θ : ℂ) + b * (fc θ : ℂ) + c * (fs θ : ℂ) := by
    funext θ
    have : ((A - B * Real.cos θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hne θ)
    simp only [hf0, hfc, hfs]
    push_cast
    field_simp
  have i0 : IntervalIntegrable (fun θ => ((f0 θ : ℝ) : ℂ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp c0).intervalIntegrable _ _
  have ic : IntervalIntegrable (fun θ => ((fc θ : ℝ) : ℂ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp cc).intervalIntegrable _ _
  have is : IntervalIntegrable (fun θ => ((fs θ : ℝ) : ℂ)) MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_ofReal.comp cs).intervalIntegrable _ _
  -- the three real integrals
  have J0 : ∫ θ in (0 : ℝ)..2 * Real.pi, f0 θ = 2 * Real.pi / Real.sqrt (A ^ 2 - B ^ 2) := by
    have h :=
      IntegralInvAddMulCosWanted.integral_one_div_add_mul_cos_eq
      A (-B) (by rw [abs_neg, abs_of_pos hB]; exact hAB)
    simp only [hf0]
    convert h using 3
    · ring
    · ring
  have Js : ∫ θ in (0 : ℝ)..2 * Real.pi, fs θ = 0 := by
    have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 2 * Real.pi) fs (2 * Real.pi)
    simp only [sub_zero, sub_self] at h
    have hr : (fun θ => fs (2 * Real.pi - θ)) = fun θ => -fs θ := by
      funext θ
      simp only [hfs, Real.sin_two_pi_sub, Real.cos_two_pi_sub, neg_div]
    rw [hr, intervalIntegral.integral_neg] at h
    linarith
  have Jc : ∫ θ in (0 : ℝ)..2 * Real.pi, fc θ =
      (A * (2 * Real.pi / Real.sqrt (A ^ 2 - B ^ 2)) - 2 * Real.pi) / B := by
    have hr : fc = fun θ => (A * f0 θ - 1) / B := by
      funext θ
      have h := hne θ
      have hB0 : B ≠ 0 := hB.ne'
      change Real.cos θ / (A - B * Real.cos θ) = (A * (1 / (A - B * Real.cos θ)) - 1) / B
      rw [div_eq_div_iff h hB0, sub_mul, mul_assoc, one_div_mul_cancel h]
      ring
    rw [hr, intervalIntegral.integral_div, intervalIntegral.integral_sub
      ((c0.intervalIntegrable _ _).const_mul A) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, J0]
    simp
  rw [hpt, intervalIntegral.integral_add ((i0.const_mul a).add (ic.const_mul b)) (is.const_mul c),
    intervalIntegral.integral_add (i0.const_mul a) (ic.const_mul b),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, J0, Jc, Js]
  simp

end Integrals

/-! ## E. The row symbols in closed form -/

section RowSymbol

variable {β : ℝ}

/-- The closed form `H(θ; ζ) = ((1 + x²) - x (1 - x²) ζ)/S - (A/S - 1)/(1 - x²)` of the diagonal
row symbols: `H_{EE}(θ) = H(θ; e^{-iθ})` and `H_{WW}(θ) = H(θ; e^{iθ})`. -/
noncomputable def mwH (x θ : ℝ) (ζ : ℂ) : ℂ :=
  ((1 + (x : ℂ) ^ 2) - x * (1 - (x : ℂ) ^ 2) * ζ) / (mwS x θ : ℂ) -
    ((mwA x θ : ℂ) / (mwS x θ : ℂ) - 1) / (1 - (x : ℂ) ^ 2)

lemma mw_exp_ne_zero (θ : ℝ) : Complex.exp (θ * I) ≠ 0 := Complex.exp_ne_zero _

/-- Facts on `A`, `B`, `S` above `β_c`. -/
lemma mw_AB (hβ : ons_betaC < β) (θ : ℝ) :
    0 < mwB (Real.tanh β) ∧ mwB (Real.tanh β) < mwA (Real.tanh β) θ ∧
      0 < mwS (Real.tanh β) θ := by
  obtain ⟨hx0, hx1, hxc⟩ := mw_tanh_bounds hβ
  have hB : 0 < mwB (Real.tanh β) := by
    unfold mwB
    have : 0 < 1 - Real.tanh β ^ 2 := by nlinarith
    positivity
  have hAB : mwB (Real.tanh β) < mwA (Real.tanh β) θ := by
    have := mw_det_pos hx0 hx1 hxc θ 0
    rw [Real.cos_zero, mul_one] at this
    linarith
  refine ⟨hB, hAB, Real.sqrt_pos.mpr ?_⟩
  nlinarith

/-- The inverse of the symbol, column by column. -/
lemma mwSymbol_inv_apply (hβ : ons_betaC < β) (θ₁ θ₂ : ℝ) (μ : Fin 4) :
    (mwSymbol β θ₁ θ₂)⁻¹ μ 0 =
        mwCol0 (Real.tanh β) ons_turnRoot (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I)) μ /
          ((mwA (Real.tanh β) θ₁ - mwB (Real.tanh β) * Real.cos θ₂ : ℝ) : ℂ) ∧
      (mwSymbol β θ₁ θ₂)⁻¹ μ 2 =
        mwCol2 (Real.tanh β) ons_turnRoot (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I)) μ /
          ((mwA (Real.tanh β) θ₁ - mwB (Real.tanh β) * Real.cos θ₂ : ℝ) : ℂ) := by
  obtain ⟨hx0, hx1, hxc⟩ := mw_tanh_bounds hβ
  have hdet := det_mwSymbol β θ₁ θ₂
  have hpos := mw_det_pos hx0 hx1 hxc θ₁ θ₂
  have hne : (mwSymbol β θ₁ θ₂).det ≠ 0 := by
    rw [hdet]; exact Complex.ofReal_ne_zero.mpr hpos.ne'
  have h₁ : Complex.exp (θ₁ * I) * (Complex.exp (θ₁ * I))⁻¹ = 1 :=
    mul_inv_cancel₀ (mw_exp_ne_zero θ₁)
  have h₂ : Complex.exp (θ₂ * I) * (Complex.exp (θ₂ * I))⁻¹ = 1 :=
    mul_inv_cancel₀ (mw_exp_ne_zero θ₂)
  have hdz : mwDetZ (Real.tanh β) (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I)) =
      (mwSymbol β θ₁ θ₂).det := by
    rw [mwSymbol, ons_symbol_det_z _ _ _ _ ons_turnRoot_sq (mw_exp_ne_zero θ₁)
      (mw_exp_ne_zero θ₂), mwDetZ]
  have hmv0 : (mwSymbol β θ₁ θ₂).mulVec (mwCol0 (Real.tanh β) ons_turnRoot
      (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I))) = (mwSymbol β θ₁ θ₂).det • Pi.single 0 1 := by
    rw [← hdz]; exact mw_mulVec_col0 _ _ _ _ ons_turnRoot_sq h₁ h₂
  have hmv2 : (mwSymbol β θ₁ θ₂).mulVec (mwCol2 (Real.tanh β) ons_turnRoot
      (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I))) = (mwSymbol β θ₁ θ₂).det • Pi.single 2 1 := by
    rw [← hdz]; exact mw_mulVec_col2 _ _ _ _ ons_turnRoot_sq h₁ h₂
  constructor
  · refine mw_inv_apply_of_mulVec _ hne ((mwSymbol β θ₁ θ₂).det⁻¹ • mwCol0 (Real.tanh β)
      ons_turnRoot (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I))) 0 ?_ μ |>.trans ?_
    · rw [Matrix.mulVec_smul, hmv0, smul_smul, inv_mul_cancel₀ hne, one_smul]
    · rw [Pi.smul_apply, smul_eq_mul, hdet, div_eq_inv_mul]
  · refine mw_inv_apply_of_mulVec _ hne ((mwSymbol β θ₁ θ₂).det⁻¹ • mwCol2 (Real.tanh β)
      ons_turnRoot (Complex.exp (θ₁ * I)) (Complex.exp (θ₂ * I))) 2 ?_ μ |>.trans ?_
    · rw [Matrix.mulVec_smul, hmv2, smul_smul, inv_mul_cancel₀ hne, one_smul]
    · rw [Pi.smul_apply, smul_eq_mul, hdet, div_eq_inv_mul]

/-- The row symbol from a trigonometric numerator. -/
lemma mwRowSymbol_eq_of_trig (hβ : ons_betaC < β) {μ ν : Fin 4} {θ₁ : ℝ} (a b c : ℂ)
    (h : ∀ θ₂ : ℝ, (mwSymbol β θ₁ θ₂)⁻¹ μ ν =
      (a + b * Real.cos θ₂ + c * Real.sin θ₂) /
        ((mwA (Real.tanh β) θ₁ - mwB (Real.tanh β) * Real.cos θ₂ : ℝ) : ℂ)) :
    mwRowSymbol β μ ν θ₁ = a / (mwS (Real.tanh β) θ₁ : ℂ) +
      b * (((mwA (Real.tanh β) θ₁ / mwS (Real.tanh β) θ₁ - 1) / mwB (Real.tanh β) : ℝ) : ℂ) := by
  obtain ⟨hB, hAB, hS⟩ := mw_AB hβ θ₁
  unfold mwRowSymbol
  simp_rw [h]
  rw [mw_integral_trig hB hAB]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hS' : (mwS (Real.tanh β) θ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have hB' : (mwB (Real.tanh β) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  rw [← mwS]
  push_cast
  field_simp

lemma mwCol0_zero (x ω z₁ z₂ : ℂ) :
    mwCol0 x ω z₁ z₂ 0 = z₁⁻¹ * x ^ 3 - z₁⁻¹ * x - z₂⁻¹ * x + x ^ 2 - x * z₂ + 1 := rfl

lemma mwCol0_two (x ω z₁ z₂ : ℂ) : mwCol0 x ω z₁ z₂ 2 = I * x ^ 2 * z₁ * (-z₂⁻¹ + z₂) := rfl

lemma mwCol2_zero (x ω z₁ z₂ : ℂ) :
    mwCol2 x ω z₁ z₂ 0 = -I * z₁⁻¹ * x ^ 2 * (-z₂⁻¹ + z₂) := rfl

lemma mwCol2_two (x ω z₁ z₂ : ℂ) :
    mwCol2 x ω z₁ z₂ 2 = -z₂⁻¹ * x + x ^ 3 * z₁ + x ^ 2 - x * z₁ - x * z₂ + 1 := rfl

/-- The closed form from the two `θ₂` integrals. -/
lemma mw_closed_form {x S A : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hS : 0 < S) (ζ : ℂ) :
    ((1 + (x : ℂ) ^ 2) - x * (1 - (x : ℂ) ^ 2) * ζ) / (S : ℂ) +
        (-2 * (x : ℂ)) * (((A / S - 1) / (2 * x * (1 - x ^ 2)) : ℝ) : ℂ) =
      ((1 + (x : ℂ) ^ 2) - x * (1 - (x : ℂ) ^ 2) * ζ) / (S : ℂ) -
        ((A : ℂ) / (S : ℂ) - 1) / (1 - (x : ℂ) ^ 2) := by
  have h1 : (1 - (x : ℂ) ^ 2) ≠ 0 := by
    have : (1 - x ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  have hx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have hS' : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  push_cast
  field_simp
  ring

lemma mwRowSymbol_zero_zero (hβ : ons_betaC < β) (θ : ℝ) :
    mwRowSymbol β 0 0 θ = mwH (Real.tanh β) θ (Complex.exp (θ * I))⁻¹ := by
  obtain ⟨hx0, hx1, -⟩ := mw_tanh_bounds hβ
  rw [mwRowSymbol_eq_of_trig hβ ((1 + (Real.tanh β : ℂ) ^ 2) - Real.tanh β *
      (1 - (Real.tanh β : ℂ) ^ 2) * (Complex.exp (θ * I))⁻¹) (-2 * Real.tanh β) 0]
  · rw [mwH, mwB, mw_closed_form hx0 hx1 (mw_AB hβ θ).2.2]
  · intro θ₂
    rw [(mwSymbol_inv_apply hβ θ θ₂ 0).1, mwCol0_zero]
    congr 1
    linear_combination (-(Real.tanh β : ℂ)) * mw_exp_add_inv θ₂

lemma mwRowSymbol_two_two (hβ : ons_betaC < β) (θ : ℝ) :
    mwRowSymbol β 2 2 θ = mwH (Real.tanh β) θ (Complex.exp (θ * I)) := by
  obtain ⟨hx0, hx1, -⟩ := mw_tanh_bounds hβ
  rw [mwRowSymbol_eq_of_trig hβ ((1 + (Real.tanh β : ℂ) ^ 2) - Real.tanh β *
      (1 - (Real.tanh β : ℂ) ^ 2) * Complex.exp (θ * I)) (-2 * Real.tanh β) 0]
  · rw [mwH, mwB, mw_closed_form hx0 hx1 (mw_AB hβ θ).2.2]
  · intro θ₂
    rw [(mwSymbol_inv_apply hβ θ θ₂ 2).2, mwCol2_two]
    congr 1
    linear_combination (-(Real.tanh β : ℂ)) * mw_exp_add_inv θ₂

/-- **The odd cofactors integrate to zero**: east-west entries of the row resolvent vanish. -/
lemma mwRowSymbol_zero_two (hβ : ons_betaC < β) (θ : ℝ) : mwRowSymbol β 0 2 θ = 0 := by
  rw [mwRowSymbol_eq_of_trig hβ 0 0 (2 * Real.tanh β ^ 2 * (Complex.exp (θ * I))⁻¹)]
  · simp
  · intro θ₂
    rw [(mwSymbol_inv_apply hβ θ θ₂ 0).2, mwCol2_zero]
    congr 1
    linear_combination (-I * (Complex.exp (θ * I))⁻¹ * (Real.tanh β : ℂ) ^ 2) *
      mw_exp_sub_inv θ₂ + (-2 * (Real.tanh β : ℂ) ^ 2 * (Complex.exp (θ * I))⁻¹ *
        (Real.sin θ₂ : ℂ)) * I_sq

lemma mwRowSymbol_two_zero (hβ : ons_betaC < β) (θ : ℝ) : mwRowSymbol β 2 0 θ = 0 := by
  rw [mwRowSymbol_eq_of_trig hβ 0 0 (-2 * Real.tanh β ^ 2 * Complex.exp (θ * I))]
  · simp
  · intro θ₂
    rw [(mwSymbol_inv_apply hβ θ θ₂ 2).1, mwCol0_two]
    congr 1
    linear_combination (I * (Real.tanh β : ℂ) ^ 2 * Complex.exp (θ * I)) *
      mw_exp_sub_inv θ₂ + (2 * (Real.tanh β : ℂ) ^ 2 * Complex.exp (θ * I) *
        (Real.sin θ₂ : ℂ)) * I_sq

end RowSymbol

/-! ## F. At `s = x⁻¹` the west-west symbol is McCoy–Wu's `φ_β` -/

section YangValue

variable {β : ℝ}

/-- `w / ‖w‖ = exp ((log w - log w̄)/2)` on the right half-plane. -/
lemma mw_exp_half_log_sub_conj {w : ℂ} (hw : 0 < w.re) :
    Complex.exp ((Complex.log w - Complex.log ((starRingEnd ℂ) w)) / 2) = w / (‖w‖ : ℂ) := by
  have harg : w.arg ≠ Real.pi := by
    have h := (Complex.abs_arg_lt_pi_div_two_iff).mpr (Or.inl hw)
    intro h'
    rw [h', abs_of_pos Real.pi_pos] at h
    linarith [Real.pi_pos]
  have hw0 : w ≠ 0 := fun h => by rw [h, Complex.zero_re] at hw; exact lt_irrefl _ hw
  have hn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw0)
  rw [Complex.log_conj w harg, Complex.sub_conj, Complex.log_im, eq_div_iff hn]
  have : ((2 * w.arg : ℝ) : ℂ) * I / 2 = w.arg * I := by push_cast; ring
  rw [this, mul_comm]
  exact Complex.norm_mul_exp_arg_mul_I w

lemma mw_conj_one_sub (a θ : ℝ) :
    (starRingEnd ℂ) (1 - (a : ℂ) * Complex.exp (θ * I)) = 1 - a * Complex.exp (-(θ * I)) := by
  rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring_nf

lemma mw_conj_one_sub_neg (a θ : ℝ) :
    (starRingEnd ℂ) (1 - (a : ℂ) * Complex.exp (-(θ * I))) = 1 - a * Complex.exp (θ * I) := by
  rw [show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring, mw_conj_one_sub]
  push_cast
  ring_nf

lemma mw_exp_neg_eq (θ : ℝ) : Complex.exp (-(θ * I)) = Complex.exp (((-θ : ℝ) : ℂ) * I) := by
  push_cast; ring_nf

lemma mw_re_one_sub_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (θ : ℝ) :
    0 < (1 - (a : ℂ) * Complex.exp (θ * I)).re := by
  rw [Complex.sub_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  nlinarith [Real.cos_le_one θ]

lemma mw_sq_norm_one_sub (a θ : ℝ) :
    ‖1 - (a : ℂ) * Complex.exp (θ * I)‖ ^ 2 = 1 - 2 * a * Real.cos θ + a ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- `φ_β(θ) = (1 - α₁ e^{iθ})(1 - α₂ e^{-iθ}) / (|1 - α₁ e^{iθ}| |1 - α₂ e^{-iθ}|)`. -/
lemma yangSymbol_eq_ratio (hβ : ons_betaC < β) (θ : ℝ) :
    yangSymbol β θ =
      (1 - (yangA1 β : ℂ) * Complex.exp (θ * I)) * (1 - (yangA2 β : ℂ) * Complex.exp (-(θ * I))) /
        ((‖1 - (yangA1 β : ℂ) * Complex.exp (θ * I)‖ : ℂ) *
          (‖1 - (yangA2 β : ℂ) * Complex.exp (-(θ * I))‖ : ℂ)) := by
  have P := yangParams_of_lt hβ
  have h1 := mw_re_one_sub_pos P.a1_pos P.a1_lt θ
  have h2 : 0 < (1 - (yangA2 β : ℂ) * Complex.exp (-(θ * I))).re := by
    rw [mw_exp_neg_eq]; exact mw_re_one_sub_pos P.a2_pos P.a2_lt _
  have e1 := mw_exp_half_log_sub_conj h1
  have e2 := mw_exp_half_log_sub_conj h2
  rw [mw_conj_one_sub] at e1
  rw [mw_conj_one_sub_neg] at e2
  rw [yangSymbol, yangLogSymbol, mul_div_mul_comm, ← e1, ← e2, ← Complex.exp_add]
  congr 1
  ring

/-- `A² - B² = (x (1 + x)²)² |1 - α₁ e^{iθ}|² |1 - α₂ e^{-iθ}|²`, so `S = x (1+x)² |…| |…|`. -/
lemma mwS_eq (hβ : ons_betaC < β) (θ : ℝ) :
    mwS (Real.tanh β) θ = Real.tanh β * (1 + Real.tanh β) ^ 2 *
      ‖1 - (yangA1 β : ℂ) * Complex.exp (θ * I)‖ *
        ‖1 - (yangA2 β : ℂ) * Complex.exp (-(θ * I))‖ := by
  obtain ⟨hx0, hx1, -⟩ := mw_tanh_bounds hβ
  obtain ⟨hA1, hA2⟩ := mw_yangA_eq (ons_betaC_pos.trans hβ)
  set x := Real.tanh β with hxdef
  set α₁ := yangA1 β
  set α₂ := yangA2 β
  have ha1 : (1 + x) * α₁ = x * (1 - x) := by rw [hA1]; field_simp
  have ha2 : x * (1 + x) * α₂ = 1 - x := by rw [hA2]; field_simp
  have n1 := mw_sq_norm_one_sub α₁ θ
  have n2 := mw_sq_norm_one_sub α₂ (-θ)
  rw [← mw_exp_neg_eq, Real.cos_neg] at n2
  set c := Real.cos θ
  have key : mwA x θ ^ 2 - mwB x ^ 2 = (x * (1 + x) ^ 2 *
      ‖1 - (α₁ : ℂ) * Complex.exp (θ * I)‖ * ‖1 - (α₂ : ℂ) * Complex.exp (-(θ * I))‖) ^ 2 := by
    rw [mul_pow, mul_pow, n1, n2, mwA, mwB]
    linear_combination (x ^ 2 * (x + 1) ^ 2 * (α₂ ^ 2 - 2 * α₂ * c + 1) *
      (-α₁ * x - α₁ + 2 * c * x + 2 * c + x ^ 2 - x)) * ha1 +
      (-(α₂ * x ^ 2 + α₂ * x - 2 * c * x ^ 2 - 2 * c * x - x + 1) *
        (2 * c * x ^ 3 - 2 * c * x + x ^ 4 - 2 * x ^ 3 + 2 * x ^ 2 + 2 * x + 1)) * ha2
  rw [mwS, key, Real.sqrt_sq]
  positivity

/-- **The MPW evaluation**: `x⁻¹ - (x⁻¹ - x) H_{WW}(θ) = φ_β(θ)`. -/
theorem yangSymbol_eq_rowSymbol (hβ : ons_betaC < β) (θ : ℝ) :
    yangSymbol β θ = ((Real.tanh β)⁻¹ : ℂ) -
      ((Real.tanh β)⁻¹ - Real.tanh β) * mwRowSymbol β 2 2 θ := by
  obtain ⟨hx0, hx1, -⟩ := mw_tanh_bounds hβ
  obtain ⟨hA1, hA2⟩ := mw_yangA_eq (ons_betaC_pos.trans hβ)
  have hS := (mw_AB hβ θ).2.2
  have hSe := mwS_eq hβ θ
  rw [mwRowSymbol_two_two hβ, yangSymbol_eq_ratio hβ, mwH]
  set x := Real.tanh β with hxdef
  set α₁ := yangA1 β
  set α₂ := yangA2 β
  have ha1r : (1 + x) * α₁ = x * (1 - x) := by rw [hA1]; field_simp
  have ha2r : x * (1 + x) * α₂ = 1 - x := by rw [hA2]; field_simp
  have ha1 : (1 + (x : ℂ)) * α₁ = x * (1 - x) := by exact_mod_cast ha1r
  have ha2 : (x : ℂ) * (1 + x) * α₂ = 1 - x := by exact_mod_cast ha2r
  set z := Complex.exp (θ * I)
  have hz : z * z⁻¹ = 1 := mul_inv_cancel₀ (mw_exp_ne_zero θ)
  have hzneg : Complex.exp (-(θ * I)) = z⁻¹ := Complex.exp_neg _
  rw [hzneg] at hSe ⊢
  have hcos : ((mwA x θ : ℝ) : ℂ) = (1 + (x : ℂ) ^ 2) ^ 2 - x * (1 - (x : ℂ) ^ 2) * (z + z⁻¹) := by
    rw [mw_exp_add_inv, mwA]; push_cast; ring
  have hnum : ((mwA x θ : ℝ) : ℂ) - (1 - (x : ℂ) ^ 2) * ((1 + (x : ℂ) ^ 2) -
      x * (1 - (x : ℂ) ^ 2) * z) = x ^ 2 * (1 + x) ^ 2 * ((1 - α₁ * z) * (1 - α₂ * z⁻¹)) := by
    rw [hcos]
    linear_combination (-α₁ * α₂ * x ^ 2 * (x + 1) ^ 2) * hz + (x ^ 2 * (-α₂ + z) * (x + 1)) * ha1 +
      (x * (z⁻¹ * x + z⁻¹ + x ^ 2 - x)) * ha2
  have hx : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0.ne'
  have h1x : (1 - (x : ℂ) ^ 2) ≠ 0 := by
    have : (1 - x ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  have h1x' : (1 + (x : ℂ)) ≠ 0 := by
    have : (1 + x : ℝ) ≠ 0 := by linarith
    exact_mod_cast this
  have hS' : ((mwS x θ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS.ne'
  have hlhs : ((x : ℂ)⁻¹) - ((x : ℂ)⁻¹ - x) * (((1 + (x : ℂ) ^ 2) - x * (1 - (x : ℂ) ^ 2) * z) /
      (mwS x θ : ℂ) - ((mwA x θ : ℂ) / (mwS x θ : ℂ) - 1) / (1 - (x : ℂ) ^ 2)) =
      (((mwA x θ : ℝ) : ℂ) - (1 - (x : ℂ) ^ 2) * ((1 + (x : ℂ) ^ 2) -
        x * (1 - (x : ℂ) ^ 2) * z)) / (x * (mwS x θ : ℂ)) := by
    field_simp
    ring
  rw [Complex.ofReal_inv, hlhs, hnum, hSe]
  have hn1 : (‖1 - (α₁ : ℂ) * z‖ : ℂ) ≠ 0 := by
    have := mw_re_one_sub_pos (yangParams_of_lt hβ).a1_pos (yangParams_of_lt hβ).a1_lt θ
    refine Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h => ?_)
    rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
  have hn2 : (‖1 - (α₂ : ℂ) * z⁻¹‖ : ℂ) ≠ 0 := by
    have := mw_re_one_sub_pos (yangParams_of_lt hβ).a2_pos (yangParams_of_lt hβ).a2_lt (-θ)
    rw [← mw_exp_neg_eq, hzneg] at this
    refine Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h => ?_)
    rw [h, Complex.zero_re] at this; exact lt_irrefl _ this
  push_cast
  field_simp

end YangValue

/-! ## G. Fourier coefficients: reflection, linearity, periodicity -/

section Fourier

/-- **Reflection.** For a `2π`-periodic `f`, the coefficients of `θ ↦ f (-θ)` are those of `f`
read backwards. -/
lemma mw_circleFourierCoeff_neg {f : ℝ → ℂ} (hf : ∀ θ, f (θ + 2 * Real.pi) = f θ) (n : ℤ) :
    circleFourierCoeff (fun θ => f (-θ)) n = circleFourierCoeff f (-n) := by
  unfold circleFourierCoeff
  refine congrArg (fun t => (2 * Real.pi : ℂ)⁻¹ * t) ?_
  set g : ℝ → ℂ := fun u => f u * Complex.exp (-(((-n : ℤ) : ℂ) * (u * I))) with hg
  have hrw : (fun θ : ℝ => f (-θ) * Complex.exp (-((n : ℂ) * (θ * I)))) = fun θ => g (-θ) := by
    funext θ
    simp only [hg]
    rw [show -(((-n : ℤ) : ℂ) * (((-θ : ℝ) : ℂ) * I)) = -((n : ℂ) * ((θ : ℂ) * I)) by
      push_cast; ring]
  have hper : Function.Periodic g (2 * Real.pi) := by
    intro u
    simp only [hg]
    have : -(((-n : ℤ) : ℂ) * (((u + 2 * Real.pi : ℝ) : ℂ) * I)) =
        -(((-n : ℤ) : ℂ) * ((u : ℂ) * I)) + (n : ℤ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [hf u, this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hrw, intervalIntegral.integral_comp_neg, neg_zero]
  have h := hper.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [neg_add_cancel, zero_add] at h
  exact h

/-- Coefficients of `a - b f` for an integrable `f`. -/
lemma mw_circleFourierCoeff_const_sub_mul {f : ℝ → ℂ} (hf : Continuous f) (a b : ℂ) (n : ℤ) :
    circleFourierCoeff (fun θ => a - b * f θ) n =
      a * (if n = 0 then 1 else 0) - b * circleFourierCoeff f n := by
  rw [← Szego.circleFourierCoeff_one, ← Szego.circleFourierCoeff_const_mul,
    ← Szego.circleFourierCoeff_const_mul]
  unfold circleFourierCoeff
  rw [← mul_sub, ← intervalIntegral.integral_sub]
  · congr 1
    apply intervalIntegral.integral_congr
    intro θ _
    simp only
    ring
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  · exact (Continuous.intervalIntegrable (by fun_prop) _ _)

lemma mw_circleFourierCoeff_zero_fun (n : ℤ) : circleFourierCoeff (fun _ => (0 : ℂ)) n = 0 := by
  simp [circleFourierCoeff]

lemma mwRowSymbol_periodic (β : ℝ) (μ ν : Fin 4) (θ : ℝ) :
    mwRowSymbol β μ ν (θ + 2 * Real.pi) = mwRowSymbol β μ ν θ := by
  have h : Complex.exp (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = Complex.exp ((θ : ℂ) * I) := by
    have : (((θ + 2 * Real.pi : ℝ) : ℂ) * I) = (θ : ℂ) * I + ((1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
      push_cast; ring
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp only [mwRowSymbol, mwSymbol, h]

end Fourier

/-! ## H. The defect determinant is a square, and its root is a Toeplitz determinant -/

section Toeplitz

variable {β : ℝ}

/-- The `N × N` Toeplitz matrix of the west-west row symbol `H_{WW}`. -/
noncomputable def mwToeplitzWW (β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  fun i j => circleFourierCoeff (mwRowSymbol β 2 2) ((i : ℤ) - (j : ℤ))

lemma mwH_neg (x θ : ℝ) (ζ : ℂ) : mwH x (-θ) ζ = mwH x θ ζ := by
  simp [mwH, mwS, mwA_neg]

/-- `H_{EE}(θ) = H_{WW}(-θ)`. -/
lemma mwRowSymbol_zero_zero_eq (hβ : ons_betaC < β) :
    mwRowSymbol β 0 0 = fun θ => mwRowSymbol β 2 2 (-θ) := by
  funext θ
  rw [mwRowSymbol_zero_zero hβ, mwRowSymbol_two_two hβ, mwH_neg, ← Complex.exp_neg]
  push_cast
  ring_nf

/-- **Block structure.** East-west entries vanish, so `R_∞|_{defect}` is block diagonal, with the
transposed Toeplitz matrix on the east darts and `T_N(H_{WW})` on the west darts. -/
theorem mwDefectResolvent_eq_blockDiagonal (hβ : ons_betaC < β) (N : ℕ) :
    mwDefectResolvent β N = Matrix.blockDiagonal
      (fun e : Fin 2 => if e = 0 then (mwToeplitzWW β N).transpose else mwToeplitzWW β N) := by
  have h02 : mwRowSymbol β 0 2 = fun _ => 0 := funext (mwRowSymbol_zero_two hβ)
  have h20 : mwRowSymbol β 2 0 = fun _ => 0 := funext (mwRowSymbol_two_zero hβ)
  have h00 := mwRowSymbol_zero_zero_eq hβ
  ext ⟨i, e⟩ ⟨j, e'⟩
  rw [Matrix.blockDiagonal_apply]
  fin_cases e <;> fin_cases e' <;>
    simp [mwDefectResolvent, mwDefectDir, mwDefectSite, h02, h20, mw_circleFourierCoeff_zero_fun,
      h00, mw_circleFourierCoeff_neg (mwRowSymbol_periodic β 2 2), mwToeplitzWW]

/-- **The infinite-volume defect determinant is a square**:
`q(s) = det (s - (s - x) T_N(H_{WW}))²`. -/
theorem mwDefectDet_eq_sq (hβ : ons_betaC < β) (N : ℕ) (s : ℝ) :
    mwDefectDet β N s = ((s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      ((s - Real.tanh β : ℝ) : ℂ) • mwToeplitzWW β N).det ^ 2 := by
  have hT : ((s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      ((s - Real.tanh β : ℝ) : ℂ) • (mwToeplitzWW β N).transpose) =
      ((s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        ((s - Real.tanh β : ℝ) : ℂ) • mwToeplitzWW β N).transpose := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one]
  have hblk : ((s : ℂ) • (1 : Matrix (Fin N × Fin 2) (Fin N × Fin 2) ℂ) -
      ((s - Real.tanh β : ℝ) : ℂ) • mwDefectResolvent β N) = Matrix.blockDiagonal
      (fun e : Fin 2 => (s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - ((s - Real.tanh β : ℝ) : ℂ) •
        (if e = 0 then (mwToeplitzWW β N).transpose else mwToeplitzWW β N)) := by
    rw [mwDefectResolvent_eq_blockDiagonal hβ]
    ext ⟨i, e⟩ ⟨j, e'⟩
    by_cases h : e = e'
    · subst h
      simp [Matrix.blockDiagonal_apply_eq, Matrix.one_apply, Prod.ext_iff]
      split_ifs <;> simp
    · simp [Matrix.blockDiagonal_apply_ne _ _ _ h, Prod.ext_iff, h]
  rw [mwDefectDet, hblk, Matrix.det_blockDiagonal, Fin.prod_univ_two]
  simp only [Fin.isValue, ite_true, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false]
  rw [hT, Matrix.det_transpose, sq]

/-- The square root as a polynomial in `s`: `P_N(s) = det (s (1 - T) + x T)`. -/
noncomputable def mwSqrtPoly (β : ℝ) (N : ℕ) : ℂ[X] :=
  ((X : ℂ[X]) • (1 - mwToeplitzWW β N).map C +
    ((Real.tanh β : ℂ) • mwToeplitzWW β N).map C).det

lemma natDegree_mwSqrtPoly_le (β : ℝ) (N : ℕ) : (mwSqrtPoly β N).natDegree ≤ N := by
  have := natDegree_det_X_add_C_le (1 - mwToeplitzWW β N) ((Real.tanh β : ℂ) • mwToeplitzWW β N)
  simpa [mwSqrtPoly] using this

lemma eval_mwSqrtPoly (β : ℝ) (N : ℕ) (z : ℂ) :
    (mwSqrtPoly β N).eval z =
      (z • (1 - mwToeplitzWW β N) + (Real.tanh β : ℂ) • mwToeplitzWW β N).det := by
  rw [mwSqrtPoly, ← Polynomial.coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply]

lemma eval_mwSqrtPoly_real (β : ℝ) (N : ℕ) (s : ℝ) :
    (mwSqrtPoly β N).eval (s : ℂ) = ((s : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
      ((s - Real.tanh β : ℝ) : ℂ) • mwToeplitzWW β N).det := by
  rw [eval_mwSqrtPoly]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  ring

lemma eval_mwSqrtPoly_tanh (β : ℝ) (N : ℕ) :
    (mwSqrtPoly β N).eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N := by
  rw [eval_mwSqrtPoly_real, sub_self, Complex.ofReal_zero, zero_smul, sub_zero, Matrix.det_smul,
    Matrix.det_one, mul_one, Fintype.card_fin]

/-- `H_{WW}` is continuous (closed form, `S > 0`). -/
lemma continuous_mwRowSymbol_two_two (hβ : ons_betaC < β) : Continuous (mwRowSymbol β 2 2) := by
  obtain ⟨hx0, hx1, -⟩ := mw_tanh_bounds hβ
  have h := funext (mwRowSymbol_two_two hβ)
  rw [h]
  have hS : ∀ θ, ((mwS (Real.tanh β) θ : ℝ) : ℂ) ≠ 0 := fun θ =>
    Complex.ofReal_ne_zero.mpr (mw_AB hβ θ).2.2.ne'
  have h1x : (1 - (Real.tanh β : ℂ) ^ 2) ≠ 0 := by
    have : (1 - Real.tanh β ^ 2 : ℝ) ≠ 0 := by nlinarith
    exact_mod_cast this
  have hA : Continuous fun θ => mwA (Real.tanh β) θ := by unfold mwA; fun_prop
  have hSc : Continuous fun θ => ((mwS (Real.tanh β) θ : ℝ) : ℂ) := by
    unfold mwS
    exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (by unfold mwA; fun_prop))
  unfold mwH
  exact ((by fun_prop : Continuous fun θ : ℝ => (1 + (Real.tanh β : ℂ) ^ 2) - Real.tanh β *
      (1 - (Real.tanh β : ℂ) ^ 2) * Complex.exp (θ * I)).div hSc hS).sub
    ((((Complex.continuous_ofReal.comp hA).div hSc hS).sub continuous_const).div_const _)

/-- **`P_N(x⁻¹) = D_N(φ_β)`.** -/
theorem eval_mwSqrtPoly_inv (hβ : ons_betaC < β) (N : ℕ) :
    (mwSqrtPoly β N).eval (((Real.tanh β)⁻¹ : ℝ) : ℂ) = toeplitzDet (yangSymbol β) N := by
  rw [eval_mwSqrtPoly, toeplitzDet]
  congr 1
  ext i j
  have hy : yangSymbol β = fun θ => ((Real.tanh β)⁻¹ : ℂ) -
      ((Real.tanh β)⁻¹ - Real.tanh β) * mwRowSymbol β 2 2 θ :=
    funext (yangSymbol_eq_rowSymbol hβ)
  rw [Matrix.of_apply, hy, mw_circleFourierCoeff_const_sub_mul (continuous_mwRowSymbol_two_two hβ)]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, mwToeplitzWW,
    Matrix.one_apply, sub_eq_zero, Nat.cast_inj, Fin.val_inj]
  push_cast
  split_ifs <;> ring

end Toeplitz

/-! ## I. The Montroll–Potts–Ward value -/

section Value

variable {β : ℝ}

/-- **`McCoyWuSquareRootValue` for the infinite-volume defect determinant**, above `β_c`, for
every `N`: the normalised square root of `q = mwDefectDet β N` takes the value `D_N(φ_β)` at
`s = x⁻¹`. -/
theorem mcCoyWuSquareRootValue_mwDefectDet (hβ : ons_betaC < β) (N : ℕ) :
    McCoyWuSquareRootValue β N (mwDefectDet β N) := by
  intro p _ hpx hsq
  have hx0 := (mw_tanh_bounds hβ).1
  have hne : (mwSqrtPoly β N).eval (Real.tanh β : ℂ) ≠ 0 := by
    rw [eval_mwSqrtPoly_tanh]
    exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hx0.ne')
  have hP : mwSqrtPoly β N = p := by
    refine mwt_poly_eq_of_sq_eval_eq (fun s => ?_) (eval_mwSqrtPoly_tanh β N |>.trans hpx.symm) hne
    rw [hsq, mwDefectDet_eq_sq hβ, eval_mwSqrtPoly_real]
  rw [← hP, eval_mwSqrtPoly_inv hβ]

/-- **Lattice magnetization = Yang**, from the torus thermodynamic limit (`C2d`) and determinant
asymptotics with the explicit limit `mwDefectDet` (`C2b`); the MPW algebra is no longer assumed. -/
theorem ising2D_magnetization_eq_yang_of_defectLimit (hβ : ons_betaC < β)
    (h1 : TorusRowThermodynamicLimit β)
    (h : ∀ N, TorusSectorSquareLimit β N (mwDefectDet β N)) :
    Ising.magnetization 2 β = yangMagnetization β :=
  ising2D_magnetization_eq_yang_of_sectorSquare hβ h1
    (fun N => ⟨_, h N, mcCoyWuSquareRootValue_mwDefectDet hβ N⟩)

/-- **Non-vacuity.** The normalised square root exists: `P_N` has degree `≤ N`, `P_N(x) = x^N`,
`P_N² = q` on `ℝ`, and `P_N(x⁻¹) = D_N(φ_β)`. -/
theorem mwSqrtPoly_spec (hβ : ons_betaC < β) (N : ℕ) :
    (mwSqrtPoly β N).natDegree ≤ N ∧
      (mwSqrtPoly β N).eval (Real.tanh β : ℂ) = (Real.tanh β : ℂ) ^ N ∧
      (∀ s : ℝ, (mwSqrtPoly β N).eval (s : ℂ) ^ 2 = mwDefectDet β N s) ∧
      (mwSqrtPoly β N).eval (((Real.tanh β)⁻¹ : ℝ) : ℂ) = toeplitzDet (yangSymbol β) N :=
  ⟨natDegree_mwSqrtPoly_le β N, eval_mwSqrtPoly_tanh β N,
    fun s => by rw [eval_mwSqrtPoly_real, mwDefectDet_eq_sq hβ], eval_mwSqrtPoly_inv hβ N⟩

/-- The McCoy–Wu Toeplitz identity under the same two inputs. -/
theorem mcCoyWuToeplitzIdentity_of_defectLimit (hβ : ons_betaC < β)
    (h1 : TorusRowThermodynamicLimit β)
    (h : ∀ N, TorusSectorSquareLimit β N (mwDefectDet β N)) :
    McCoyWuToeplitzIdentity β :=
  mcCoyWuToeplitzIdentity_of_sectorSquare (ons_betaC_pos.trans hβ) hβ.ne' h1
    (fun N => ⟨_, h N, mcCoyWuSquareRootValue_mwDefectDet hβ N⟩)

end Value

end StatMech.Onsager
