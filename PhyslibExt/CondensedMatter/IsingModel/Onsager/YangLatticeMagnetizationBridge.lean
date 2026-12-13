/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Onsager.MagnetizationBetaOneEighth
public import PhyslibExt.CondensedMatter.IsingModel.FKRepresentation.MagnetizationFK
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!

# Yang's magnetization on the lattice: the Toeplitz / Szegő bridge

`MagnetizationBetaOneEighth` studies Yang's closed form `yangMagnetization β` and proves
`β = 1/8` for it, but does not identify it with the lattice spontaneous magnetization. This file
connects it to `Ising.magnetization 2 β`, the plus-state magnetization `⟨σ_0⟩⁺_β` of the
square-lattice model with unit couplings already defined in the library.

The route is the McCoy–Wu one. For `β > β_c` the row two-point function is a Toeplitz determinant
`⟨σ_{0,0} σ_{N,0}⟩ = det (φ̂_{i-j})_{0 ≤ i,j < N}` of the symbol

`φ_β(θ) = [(1 - α₁ e^{iθ})(1 - α₂ e^{-iθ}) / ((1 - α₁ e^{-iθ})(1 - α₂ e^{iθ}))]^{1/2}`,

`α₁ = z (1 - z)/(1 + z)`, `α₂ = (1 - z)/(z (1 + z))`, `z = tanh β`. With `t = e^{2β}` these are
`z = (t - 1)/(t + 1)`, `α₁ = z/t`, `α₂ = 1/(z t)`, and `0 < α₁, α₂ < 1` exactly when `β > β_c`.

## i. What is proved, and what is assumed

Proved here, with no hypothesis:

* the log-symbol of `φ_β` has the absolutely convergent Fourier expansion
  `log φ_β(θ) = ∑_{k ∈ ℤ} c_k e^{ikθ}` with `c_{±n} = ±(α₂ⁿ - α₁ⁿ)/(2n)`
  (`yangSymbol_eq_exp_tsum`); the symbol squared is McCoy–Wu's rational ratio
  (`yangSymbol_sq`);
* the coefficients lie in the Krein algebra: `∑ |c_k| < ∞` and `∑ |k| |c_k|² < ∞`;
* the Szegő constant in closed form:
  `∑_{k ≥ 1} k c_k c_{-k} = ¼ log ((1 - α₁²)(1 - α₂²)/(1 - α₁ α₂)²)`
  (`hasSum_yangSzegoSeries`), and this ratio is exactly `1 - sinh⁻⁴ 2β` (`yangSzegoRatio_eq`),
  so `E(φ_β) = (1 - sinh⁻⁴ 2β)^{1/4} = yangMagnetization β ^ 2` (`yangSzegoConstant_eq`).

Assumed, as three named `Prop`s (literature theorems, none of them proved here):

* `StrongSzegoTheorem`: the strong Szegő limit theorem on the Krein algebra
  (Szegő 1952, Ibragimov 1968; for complex symbols Widom 1976);
* `McCoyWuToeplitzIdentity β`: `⟨σ_{0,0} σ_{N,0}⟩⁺_β = det T_N(φ_β)` (Montroll–Potts–Ward 1963,
  McCoy–Wu 1973 Ch. X–XI);
* `PlusStateRowClustering β`: `⟨σ_{0,0} σ_{N,0}⟩⁺_β → m*(β)²` (clustering of the plus state).

Under these, `Ising.magnetization 2 β = yangMagnetization β` for every `β > β_c`
(`ising2D_magnetization_eq_yang`), and the PR #15 results transfer to the lattice: exponent `1/8`
with amplitude `2^{7/16}` (`ising2D_magnetization_div_rpow_tendsto`,
`ising2D_magnetization_log_div_log_tendsto`) and `Ising.betaC 2 ≤ β_c^{Onsager}`
(`ising2D_betaC_le_ons_betaC`).

So the lattice `β = 1/8` here is conditional on the three `Prop`s above; it is not
unconditional.

## ii. Table of contents

- A. The parameters `t`, `z`, `α₁`, `α₂`
- B. Fourier coefficients, Toeplitz determinants and the named `Prop`s
- C. The symbol and its log-Fourier expansion
- D. Krein-algebra summability
- E. The Szegő constant in closed form
- F. The bridge and the lattice exponent

## iii. References

- B. M. McCoy and T. T. Wu, *The Two-Dimensional Ising Model*, Harvard (1973), Ch. X–XI
- E. W. Montroll, R. B. Potts and J. C. Ward, J. Math. Phys. 4 (1963) 308-322
- H. Widom, *Asymptotic behavior of block Toeplitz matrices and determinants II*,
  Adv. Math. 21 (1976) 1-29
- A. Böttcher and B. Silbermann, *Analysis of Toeplitz Operators*, 2nd ed., Springer (2006),
  Ch. 10

-/

@[expose] public section

namespace StatMech.Onsager

open Real Filter Topology Set Complex
open StatMech.Lattice

/-! ## A. The parameters -/

/-- `t = e^{2β}`. -/
noncomputable def yangT (β : ℝ) : ℝ := Real.exp (2 * β)

/-- `z = (t - 1)/(t + 1) = tanh β`. -/
noncomputable def yangZ (β : ℝ) : ℝ := (yangT β - 1) / (yangT β + 1)

/-- `α₁ = z (1 - z)/(1 + z) = z / t`. -/
noncomputable def yangA1 (β : ℝ) : ℝ := yangZ β / yangT β

/-- `α₂ = (1 - z)/(z (1 + z)) = 1 / (z t)`. -/
noncomputable def yangA2 (β : ℝ) : ℝ := 1 / (yangZ β * yangT β)

lemma yangT_pos (β : ℝ) : 0 < yangT β := Real.exp_pos _

lemma exp_two_ons_betaC : Real.exp (2 * ons_betaC) = 1 + Real.sqrt 2 := by
  have h : 2 * ons_betaC = Real.log (1 + Real.sqrt 2) := by unfold ons_betaC; ring
  rw [h, Real.exp_log (by positivity)]

lemma yangT_gt_of_lt {β : ℝ} (hβ : ons_betaC < β) : 1 + Real.sqrt 2 < yangT β := by
  rw [← exp_two_ons_betaC, yangT]
  exact Real.exp_lt_exp.mpr (by linarith)

/-- `z = tanh β`. -/
lemma yangZ_eq_tanh (β : ℝ) : yangZ β = Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, yangZ, yangT]
  have h1 : Real.exp (2 * β) = Real.exp β * Real.exp β := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-β) = (Real.exp β)⁻¹ := Real.exp_neg β
  have hpos := Real.exp_pos β
  rw [h1, h2]
  field_simp

/-- Facts on `t`, `z`, `α₁`, `α₂` above `β_c`. -/
structure YangParams (β : ℝ) : Prop where
  t_gt : 1 + Real.sqrt 2 < yangT β
  z_pos : 0 < yangZ β
  a1_pos : 0 < yangA1 β
  a1_lt : yangA1 β < 1
  a2_pos : 0 < yangA2 β
  a2_lt : yangA2 β < 1

lemma yangParams_of_lt {β : ℝ} (hβ : ons_betaC < β) : YangParams β := by
  have ht := yangT_gt_of_lt hβ
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set t := yangT β with htdef
  have ht1 : 1 < t := by linarith
  have hz : 0 < yangZ β := by unfold yangZ; rw [← htdef]; exact div_pos (by linarith) (by linarith)
  have hzt : 0 < yangZ β * t := mul_pos hz (by linarith)
  -- `(t - 1)^2 > 2`, i.e. `t^2 - 2 t - 1 > 0`
  have hq : 0 < t ^ 2 - 2 * t - 1 := by nlinarith
  refine ⟨ht, hz, div_pos hz (by linarith), ?_, by unfold yangA2; positivity, ?_⟩
  · unfold yangA1
    rw [← htdef, div_lt_one (by linarith)]
    unfold yangZ; rw [← htdef, div_lt_iff₀ (by linarith)]; nlinarith
  · unfold yangA2
    rw [← htdef, div_lt_one hzt]
    unfold yangZ; rw [← htdef, div_mul_eq_mul_div, lt_div_iff₀ (by linarith)]; nlinarith

/-! ## B. Fourier coefficients, Toeplitz determinants and the named `Prop`s -/

/-- The `n`-th Fourier coefficient `(2π)⁻¹ ∫₀^{2π} f(θ) e^{-inθ} dθ` of a function on the
circle, given on `[0, 2π]`. -/
noncomputable def circleFourierCoeff (f : ℝ → ℂ) (n : ℤ) : ℂ :=
  (2 * π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * π, f θ * Complex.exp (-((n : ℂ) * (θ * I)))

/-- The Toeplitz determinant `D_N(f) = det (f̂_{i-j})_{0 ≤ i, j < N}`. -/
noncomputable def toeplitzDet (f : ℝ → ℂ) (N : ℕ) : ℂ :=
  (Matrix.of fun i j : Fin N => circleFourierCoeff f ((i : ℤ) - (j : ℤ))).det

/-- The symbol `θ ↦ exp (∑_{k ∈ ℤ} c_k e^{ikθ})` with log-Fourier coefficients `c`. -/
noncomputable def expSymbol (c : ℤ → ℂ) (θ : ℝ) : ℂ :=
  Complex.exp (∑' k : ℤ, c k * Complex.exp ((k : ℂ) * (θ * I)))

/-- **Strong Szegő limit theorem** (named `Prop`, not proved here). If the log-symbol
coefficients `c` lie in the Krein algebra, `∑ |c_k| < ∞` and `∑ |k| |c_k|² < ∞`, then
`D_N(e^{∑ c_k e^{ikθ}}) / e^{N c_0} → exp (∑_{k ≥ 1} k c_k c_{-k})`.
Szegő (1952), Ibragimov (1968); for complex-valued log-symbols Widom (1976); see
Böttcher–Silbermann, *Analysis of Toeplitz Operators*, Ch. 10. -/
def StrongSzegoTheorem : Prop :=
  ∀ c : ℤ → ℂ, Summable (fun k => ‖c k‖) → Summable (fun k : ℤ => |(k : ℝ)| * ‖c k‖ ^ 2) →
    Tendsto (fun N : ℕ => toeplitzDet (expSymbol c) N / Complex.exp (N * c 0)) atTop
      (𝓝 (Complex.exp (∑' k : ℕ, ((k : ℂ) + 1) * c (k + 1) * c (-((k : ℤ) + 1)))))

/-- The site `(N, 0)` of `ℤ²`. -/
def rowSite (N : ℕ) : Site 2 := fun i => if i = 0 then (N : ℤ) else 0

/-- The plus-state row two-point function `⟨σ_{0,0} σ_{N,0}⟩⁺_β` at zero field, in the plus state
`Ising.plusState 2 β 0` that defines `Ising.magnetization 2 β`. -/
noncomputable def plusRowTwoPoint (β : ℝ) (N : ℕ) : ℝ :=
  ∫ ω, Ising.spin ω (Percolation.origin 2) * Ising.spin ω (rowSite N)
    ∂(Ising.plusState 2 β 0 : MeasureTheory.Measure (ConfigSpace (Site 2)))

/-! ## C. The symbol and its log-Fourier expansion -/

/-- The log-symbol `½ [log(1 - α₁ e^{iθ}) + log(1 - α₂ e^{-iθ}) - log(1 - α₁ e^{-iθ})
- log(1 - α₂ e^{iθ})]` (principal logarithms; every argument has positive real part). -/
noncomputable def yangLogSymbol (β θ : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.log (1 - yangA1 β * Complex.exp (θ * I))
    + Complex.log (1 - yangA2 β * Complex.exp (-(θ * I)))
    - Complex.log (1 - yangA1 β * Complex.exp (-(θ * I)))
    - Complex.log (1 - yangA2 β * Complex.exp (θ * I)))

/-- McCoy–Wu's row symbol `φ_β = exp (log-symbol)`. -/
noncomputable def yangSymbol (β θ : ℝ) : ℂ := Complex.exp (yangLogSymbol β θ)

/-- The real coefficient `(α₂ⁿ - α₁ⁿ)/(2n)` (zero at `n = 0`). -/
noncomputable def yangCoeffNat (β : ℝ) (n : ℕ) : ℝ :=
  (yangA2 β ^ n - yangA1 β ^ n) / (2 * n)

/-- The log-Fourier coefficients `c_k = sign k · (α₂^{|k|} - α₁^{|k|})/(2|k|)`. -/
noncomputable def yangLogCoeff (β : ℝ) (k : ℤ) : ℂ :=
  ((Int.sign k : ℝ) * yangCoeffNat β k.natAbs : ℝ)

lemma yangLogCoeff_nat (β : ℝ) (n : ℕ) : yangLogCoeff β n = (yangCoeffNat β n : ℂ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [yangLogCoeff, yangCoeffNat]
  · simp [yangLogCoeff, Int.sign_natCast_of_ne_zero hn.ne']

lemma yangLogCoeff_neg_nat (β : ℝ) (n : ℕ) :
    yangLogCoeff β (-(n : ℤ)) = -(yangCoeffNat β n : ℂ) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [yangLogCoeff, yangCoeffNat]
  · simp [yangLogCoeff, Int.sign_neg, Int.sign_natCast_of_ne_zero hn.ne']

lemma yangLogCoeff_zero (β : ℝ) : yangLogCoeff β 0 = 0 := by
  simpa [yangCoeffNat] using yangLogCoeff_nat β 0

lemma norm_mul_exp_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    ‖(a : ℂ) * Complex.exp (x * I)‖ < 1 := by
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ha0]
  linarith

lemma norm_mul_exp_neg_lt_one {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (x : ℝ) :
    ‖(a : ℂ) * Complex.exp (-(x * I))‖ < 1 := by
  have : -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this]; exact norm_mul_exp_lt_one ha0 ha1 _

/-- One `log (1 - a w)` term: `∑ₙ (a w)ⁿ / n = -log (1 - a w)`. -/
lemma hasSum_log_term {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (w : ℂ) (hw : ‖w‖ = 1) :
    HasSum (fun n : ℕ => (a : ℂ) ^ n * w ^ n / n) (-Complex.log (1 - a * w)) := by
  have hn : ‖(a : ℂ) * w‖ < 1 := by
    rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha0]; linarith
  simpa [mul_pow] using Complex.hasSum_taylorSeries_neg_log hn

/-- **Log-Fourier expansion of the symbol.** For `β > β_c`,
`log φ_β(θ) = ∑_{k ∈ ℤ} c_k e^{ikθ}`. -/
theorem hasSum_yangLogSymbol {β : ℝ} (hβ : ons_betaC < β) (θ : ℝ) :
    HasSum (fun k : ℤ => yangLogCoeff β k * Complex.exp ((k : ℂ) * (θ * I)))
      (yangLogSymbol β θ) := by
  have P := yangParams_of_lt hβ
  set w := Complex.exp (θ * I) with hw
  set wb := Complex.exp (-(θ * I)) with hwb
  have hw1 : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hwb1 : ‖wb‖ = 1 := by
    have : -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I := by push_cast; ring
    rw [hwb, this]; exact Complex.norm_exp_ofReal_mul_I _
  have A1 := hasSum_log_term P.a1_pos P.a1_lt w hw1
  have A2 := hasSum_log_term P.a2_pos P.a2_lt w hw1
  have B1 := hasSum_log_term P.a1_pos P.a1_lt wb hwb1
  have B2 := hasSum_log_term P.a2_pos P.a2_lt wb hwb1
  -- nonnegative frequencies
  have Hpos : HasSum (fun n : ℕ => yangLogCoeff β n * Complex.exp (((n : ℤ) : ℂ) * (θ * I)))
      ((1 / 2 : ℂ) * (-Complex.log (1 - yangA2 β * w) - -Complex.log (1 - yangA1 β * w))) := by
    refine ((A2.sub A1).mul_left (1 / 2 : ℂ)).congr_fun ?_
    intro n
    rw [yangLogCoeff_nat, yangCoeffNat]
    have : Complex.exp (((n : ℤ) : ℂ) * (θ * I)) = w ^ n := by
      rw [hw, ← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [this]; push_cast; ring
  -- nonpositive frequencies
  have Hneg : HasSum (fun n : ℕ => yangLogCoeff β (-(n : ℤ))
        * Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (θ * I)))
      ((1 / 2 : ℂ) * (-Complex.log (1 - yangA1 β * wb) - -Complex.log (1 - yangA2 β * wb))) := by
    refine ((B1.sub B2).mul_left (1 / 2 : ℂ)).congr_fun ?_
    intro n
    rw [yangLogCoeff_neg_nat, yangCoeffNat]
    have : Complex.exp (((-(n : ℤ) : ℤ) : ℂ) * (θ * I)) = wb ^ n := by
      rw [hwb, ← Complex.exp_nat_mul]; push_cast; ring_nf
    rw [this]; push_cast; ring
  have H := HasSum.of_nat_of_neg
    (f := fun k : ℤ => yangLogCoeff β k * Complex.exp ((k : ℂ) * (θ * I))) Hpos Hneg
  convert H using 1
  simp only [yangLogCoeff_zero, zero_mul, sub_zero, yangLogSymbol]
  ring

/-- `φ_β = expSymbol c` with the explicit log-Fourier coefficients. -/
theorem yangSymbol_eq_expSymbol {β : ℝ} (hβ : ons_betaC < β) :
    yangSymbol β = expSymbol (yangLogCoeff β) := by
  funext θ
  rw [yangSymbol, expSymbol, (hasSum_yangLogSymbol hβ θ).tsum_eq]

/-- The symbol squared is McCoy–Wu's ratio
`(1 - α₁ e^{iθ})(1 - α₂ e^{-iθ}) / ((1 - α₁ e^{-iθ})(1 - α₂ e^{iθ}))`. -/
theorem yangSymbol_sq {β : ℝ} (hβ : ons_betaC < β) (θ : ℝ) :
    yangSymbol β θ ^ 2 =
      (1 - yangA1 β * Complex.exp (θ * I)) * (1 - yangA2 β * Complex.exp (-(θ * I)))
        / ((1 - yangA1 β * Complex.exp (-(θ * I))) * (1 - yangA2 β * Complex.exp (θ * I))) := by
  have P := yangParams_of_lt hβ
  have ne : ∀ {a : ℝ}, 0 < a → a < 1 → ∀ w : ℂ, ‖(a : ℂ) * w‖ < 1 → (1 - a * w : ℂ) ≠ 0 := by
    intro a _ _ w h h0
    have : (a : ℂ) * w = 1 := by linear_combination -h0
    rw [this, norm_one] at h; exact lt_irrefl _ h
  have n1 := ne P.a1_pos P.a1_lt _ (norm_mul_exp_lt_one P.a1_pos P.a1_lt θ)
  have n2 := ne P.a2_pos P.a2_lt _ (norm_mul_exp_neg_lt_one P.a2_pos P.a2_lt θ)
  have n3 := ne P.a1_pos P.a1_lt _ (norm_mul_exp_neg_lt_one P.a1_pos P.a1_lt θ)
  have n4 := ne P.a2_pos P.a2_lt _ (norm_mul_exp_lt_one P.a2_pos P.a2_lt θ)
  rw [yangSymbol, ← Complex.exp_nat_mul, yangLogSymbol]
  have : ((2 : ℕ) : ℂ) * ((1 / 2 : ℂ) * (Complex.log (1 - yangA1 β * Complex.exp (θ * I))
      + Complex.log (1 - yangA2 β * Complex.exp (-(θ * I)))
      - Complex.log (1 - yangA1 β * Complex.exp (-(θ * I)))
      - Complex.log (1 - yangA2 β * Complex.exp (θ * I)))) =
      Complex.log (1 - yangA1 β * Complex.exp (θ * I))
      + Complex.log (1 - yangA2 β * Complex.exp (-(θ * I)))
      - Complex.log (1 - yangA1 β * Complex.exp (-(θ * I)))
      - Complex.log (1 - yangA2 β * Complex.exp (θ * I)) := by push_cast; ring
  rw [this, Complex.exp_sub, Complex.exp_sub, Complex.exp_add, Complex.exp_log n1,
    Complex.exp_log n2, Complex.exp_log n3, Complex.exp_log n4]
  field_simp

/-! ## D. Krein-algebra summability -/

lemma abs_yangCoeffNat_le {β : ℝ} (hβ : ons_betaC < β) (n : ℕ) :
    |yangCoeffNat β n| ≤ yangA1 β ^ n + yangA2 β ^ n := by
  have P := yangParams_of_lt hβ
  have h1 := pow_pos P.a1_pos n
  have h2 := pow_pos P.a2_pos n
  have hab : |yangA2 β ^ n - yangA1 β ^ n| ≤ yangA1 β ^ n + yangA2 β ^ n := by
    rw [abs_le]; constructor <;> linarith
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [yangCoeffNat]
  · rw [yangCoeffNat, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n)]
    have h2n : (1 : ℝ) ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    calc |yangA2 β ^ n - yangA1 β ^ n| / (2 * n) ≤ |yangA2 β ^ n - yangA1 β ^ n| :=
          div_le_self (abs_nonneg _) h2n
      _ ≤ _ := hab

lemma natAbs_mul_abs_yangCoeffNat_le {β : ℝ} (hβ : ons_betaC < β) (n : ℕ) :
    (n : ℝ) * |yangCoeffNat β n| ≤ 1 := by
  have P := yangParams_of_lt hβ
  have h1 := pow_pos P.a1_pos n
  have h2 := pow_pos P.a2_pos n
  have h1' : yangA1 β ^ n ≤ 1 := pow_le_one₀ P.a1_pos.le P.a1_lt.le
  have h2' : yangA2 β ^ n ≤ 1 := pow_le_one₀ P.a2_pos.le P.a2_lt.le
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [yangCoeffNat, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * n),
      mul_div_assoc', div_le_one (by positivity)]
    have : |yangA2 β ^ n - yangA1 β ^ n| ≤ 1 := by rw [abs_le]; constructor <;> linarith
    nlinarith [abs_nonneg (yangA2 β ^ n - yangA1 β ^ n)]

lemma norm_yangLogCoeff (β : ℝ) (k : ℤ) :
    ‖yangLogCoeff β k‖ = |(Int.sign k : ℝ)| * |yangCoeffNat β k.natAbs| := by
  rw [yangLogCoeff, Complex.norm_real, Real.norm_eq_abs, abs_mul]

lemma norm_yangLogCoeff_le {β : ℝ} (hβ : ons_betaC < β) (k : ℤ) :
    ‖yangLogCoeff β k‖ ≤ yangA1 β ^ k.natAbs + yangA2 β ^ k.natAbs := by
  rw [norm_yangLogCoeff]
  have hs : |(Int.sign k : ℝ)| ≤ 1 := by
    rcases Int.sign_trichotomy k with h | h | h <;> simp [h]
  calc |(Int.sign k : ℝ)| * |yangCoeffNat β k.natAbs| ≤ 1 * |yangCoeffNat β k.natAbs| :=
        mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact abs_yangCoeffNat_le hβ _

lemma summable_geom_natAbs {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) :
    Summable (fun k : ℤ => a ^ k.natAbs) := by
  have g : Summable (fun n : ℕ => a ^ n) := summable_geometric_of_lt_one ha0 ha1
  exact Summable.of_nat_of_neg (by simpa using g) (by simpa using g)

/-- `∑ |c_k| < ∞`. -/
theorem summable_norm_yangLogCoeff {β : ℝ} (hβ : ons_betaC < β) :
    Summable (fun k => ‖yangLogCoeff β k‖) := by
  have P := yangParams_of_lt hβ
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_yangLogCoeff_le hβ) ?_
  exact (summable_geom_natAbs P.a1_pos.le P.a1_lt).add
    (summable_geom_natAbs P.a2_pos.le P.a2_lt)

/-- `∑ |k| |c_k|² < ∞`. -/
theorem summable_abs_mul_norm_sq_yangLogCoeff {β : ℝ} (hβ : ons_betaC < β) :
    Summable (fun k : ℤ => |(k : ℝ)| * ‖yangLogCoeff β k‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun k => ?_)
    (summable_norm_yangLogCoeff hβ)
  -- `|k| |c_k| ≤ 1`, so `|k| |c_k|² ≤ |c_k|`
  have hk : |(k : ℝ)| * ‖yangLogCoeff β k‖ ≤ 1 := by
    rw [norm_yangLogCoeff]
    have hs : |(Int.sign k : ℝ)| ≤ 1 := by
      rcases Int.sign_trichotomy k with h | h | h <;> simp [h]
    have habs : |(k : ℝ)| = (k.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    rw [habs]
    calc (k.natAbs : ℝ) * (|(Int.sign k : ℝ)| * |yangCoeffNat β k.natAbs|)
        = |(Int.sign k : ℝ)| * ((k.natAbs : ℝ) * |yangCoeffNat β k.natAbs|) := by ring
      _ ≤ 1 * 1 := mul_le_mul hs (natAbs_mul_abs_yangCoeffNat_le hβ _)
          (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hn := norm_nonneg (yangLogCoeff β k)
  calc |(k : ℝ)| * ‖yangLogCoeff β k‖ ^ 2
        = (|(k : ℝ)| * ‖yangLogCoeff β k‖) * ‖yangLogCoeff β k‖ := by ring
    _ ≤ 1 * ‖yangLogCoeff β k‖ := mul_le_mul_of_nonneg_right hk hn
    _ = ‖yangLogCoeff β k‖ := one_mul _

/-! ## E. The Szegő constant in closed form -/

/-- The ratio `(1 - α₁²)(1 - α₂²)/(1 - α₁ α₂)²`. -/
noncomputable def yangSzegoRatio (β : ℝ) : ℝ :=
  (1 - yangA1 β ^ 2) * (1 - yangA2 β ^ 2) / (1 - yangA1 β * yangA2 β) ^ 2

/-- The ratio is Yang's `1 - sinh⁻⁴ 2β`. -/
theorem yangSzegoRatio_eq {β : ℝ} (hβ : ons_betaC < β) : yangSzegoRatio β = yangMagEighth β := by
  have P := yangParams_of_lt hβ
  have ht := P.t_gt
  have hs : 0 < Real.sqrt 2 := by positivity
  have hsinh : Real.sinh (2 * β) = (yangT β - (yangT β)⁻¹) / 2 := by
    rw [Real.sinh_eq, yangT, Real.exp_neg]
  rw [yangSzegoRatio, yangMagEighth, hsinh, yangA1, yangA2, yangZ]
  set t := yangT β
  have ht0 : t ≠ 0 := by intro h; linarith
  have ht1 : t - 1 ≠ 0 := by intro h; linarith
  have ht2 : t + 1 ≠ 0 := by intro h; linarith
  have ht3 : t ^ 2 - 1 ≠ 0 := by intro h; nlinarith
  have ht4 : t - t⁻¹ ≠ 0 := by
    intro h
    have : t * (t - t⁻¹) = t ^ 2 - 1 := by field_simp
    rw [h, mul_zero] at this; exact ht3 this.symm
  field_simp
  ring

lemma yangSzegoRatio_pos {β : ℝ} (hβ : ons_betaC < β) : 0 < yangSzegoRatio β := by
  rw [yangSzegoRatio_eq hβ]; exact yangMagEighth_pos hβ

/-- The real Szegő series `∑_{n ≥ 0} (n+1) c_{n+1} c_{-(n+1)}` sums to
`¼ log ((1 - α₁²)(1 - α₂²)/(1 - α₁ α₂)²)`. -/
theorem hasSum_yangSzegoSeries {β : ℝ} (hβ : ons_betaC < β) :
    HasSum (fun n : ℕ => ((n : ℝ) + 1) * yangCoeffNat β (n + 1) * -yangCoeffNat β (n + 1))
      ((1 / 4) * Real.log (yangSzegoRatio β)) := by
  have P := yangParams_of_lt hβ
  set a := yangA1 β
  set b := yangA2 β
  have ha : |a ^ 2| < 1 := by
    rw [abs_of_pos (pow_pos P.a1_pos 2)]; nlinarith [P.a1_pos, P.a1_lt]
  have hb : |b ^ 2| < 1 := by
    rw [abs_of_pos (pow_pos P.a2_pos 2)]; nlinarith [P.a2_pos, P.a2_lt]
  have hab : |a * b| < 1 := by
    rw [abs_of_pos (mul_pos P.a1_pos P.a2_pos)]; nlinarith [P.a1_pos, P.a1_lt, P.a2_pos, P.a2_lt]
  have S := ((Real.hasSum_pow_div_log_of_abs_lt_one hb).sub
    ((Real.hasSum_pow_div_log_of_abs_lt_one hab).mul_left 2)).add
    (Real.hasSum_pow_div_log_of_abs_lt_one ha)
  have S' := S.mul_left (-(1 / 4 : ℝ))
  have hlog : Real.log (yangSzegoRatio β) =
      Real.log (1 - a ^ 2) + Real.log (1 - b ^ 2) - 2 * Real.log (1 - a * b) := by
    have h1 : 0 < 1 - a ^ 2 := by nlinarith [P.a1_pos, P.a1_lt]
    have h2 : 0 < 1 - b ^ 2 := by nlinarith [P.a2_pos, P.a2_lt]
    have h3 : 0 < 1 - a * b := by nlinarith [P.a1_pos, P.a1_lt, P.a2_pos, P.a2_lt]
    rw [yangSzegoRatio, Real.log_div (by positivity) (by positivity),
      Real.log_mul h1.ne' h2.ne', Real.log_pow]
    push_cast; ring
  rw [hlog]
  convert S' using 1
  · funext n
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [yangCoeffNat]
    push_cast
    rw [mul_pow, ← pow_mul, ← pow_mul]
    field_simp
    ring
  · ring

/-- The Szegő constant `E(φ_β) = exp (∑_{k ≥ 1} k c_k c_{-k})` equals `yangMagnetization β ^ 2`,
i.e. `(1 - sinh⁻⁴ 2β)^{1/4}`. -/
theorem yangSzegoConstant_eq {β : ℝ} (hβ : ons_betaC < β) :
    Complex.exp (∑' k : ℕ, ((k : ℂ) + 1) * yangLogCoeff β (k + 1)
        * yangLogCoeff β (-((k : ℤ) + 1))) = ((yangMagnetization β ^ 2 : ℝ) : ℂ) := by
  have H := hasSum_yangSzegoSeries hβ
  have Hc := (Complex.hasSum_ofReal.mpr H)
  have hfun : (fun k : ℕ => ((k : ℂ) + 1) * yangLogCoeff β (k + 1)
      * yangLogCoeff β (-((k : ℤ) + 1))) =
      fun n : ℕ =>
        ((((n : ℝ) + 1) * yangCoeffNat β (n + 1) * -yangCoeffNat β (n + 1) : ℝ) : ℂ) := by
    funext n
    have e1 : ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e1, yangLogCoeff_nat, yangLogCoeff_neg_nat]
    push_cast; ring
  rw [hfun, Hc.tsum_eq, ← Complex.ofReal_exp]
  congr 1
  have hpos := yangSzegoRatio_pos hβ
  rw [yangMagnetization_eq_of_lt hβ, ← yangSzegoRatio_eq hβ, ← Real.rpow_natCast,
    ← Real.rpow_mul hpos.le, Real.rpow_def_of_pos hpos]
  norm_num
  ring_nf

/-! ## F. The bridge and the lattice exponent -/

/-- **Toeplitz identity** (named `Prop`, not proved here): for `β > β_c` the plus-state row
two-point function is the Toeplitz determinant of McCoy–Wu's symbol,
`⟨σ_{0,0} σ_{N,0}⟩⁺_β = D_N(φ_β)` for every `N`.
Montroll–Potts–Ward (1963); McCoy–Wu (1973), Ch. X–XI. -/
def McCoyWuToeplitzIdentity (β : ℝ) : Prop :=
  ∀ N : ℕ, ((plusRowTwoPoint β N : ℝ) : ℂ) = toeplitzDet (yangSymbol β) N

/-- **Clustering of the plus state along a row** (named `Prop`, not proved here):
`⟨σ_{0,0} σ_{N,0}⟩⁺_β → m*(β)²` as `N → ∞`. -/
def PlusStateRowClustering (β : ℝ) : Prop :=
  Tendsto (fun N : ℕ => plusRowTwoPoint β N) atTop (𝓝 (Ising.magnetization 2 β ^ 2))

/-- Under the strong Szegő theorem, `D_N(φ_β) → yangMagnetization β ^ 2`. -/
theorem tendsto_toeplitzDet_yangSymbol {β : ℝ} (hβ : ons_betaC < β)
    (hS : StrongSzegoTheorem) :
    Tendsto (fun N : ℕ => toeplitzDet (yangSymbol β) N) atTop
      (𝓝 ((yangMagnetization β ^ 2 : ℝ) : ℂ)) := by
  have h := hS (yangLogCoeff β) (summable_norm_yangLogCoeff hβ)
    (summable_abs_mul_norm_sq_yangLogCoeff hβ)
  rw [yangSzegoConstant_eq hβ] at h
  simpa [yangLogCoeff_zero, yangSymbol_eq_expSymbol hβ] using h

/-- **The bridge.** Under the strong Szegő theorem, the McCoy–Wu Toeplitz identity and
clustering, the lattice spontaneous magnetization `Ising.magnetization 2 β` equals Yang's
closed form for every `β > β_c`. -/
theorem ising2D_magnetization_eq_yang {β : ℝ} (hβ : ons_betaC < β)
    (hS : StrongSzegoTheorem) (hT : McCoyWuToeplitzIdentity β)
    (hC : PlusStateRowClustering β) :
    Ising.magnetization 2 β = yangMagnetization β := by
  have hD := tendsto_toeplitzDet_yangSymbol hβ hS
  have hG : Tendsto (fun N : ℕ => ((plusRowTwoPoint β N : ℝ) : ℂ)) atTop
      (𝓝 ((yangMagnetization β ^ 2 : ℝ) : ℂ)) := by
    exact hD.congr fun N => (hT N).symm
  have hG' : Tendsto (fun N : ℕ => plusRowTwoPoint β N) atTop
      (𝓝 (yangMagnetization β ^ 2)) := by
    have := (Complex.continuous_re.tendsto _).comp hG
    simpa only [Function.comp_def, Complex.ofReal_re] using this
  have hsq : Ising.magnetization 2 β ^ 2 = yangMagnetization β ^ 2 :=
    tendsto_nhds_unique hC hG'
  have hβ0 : 0 ≤ β := by
    have : 0 < ons_betaC := by
      unfold ons_betaC
      have : 1 < 1 + Real.sqrt 2 := by have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2); linarith
      have := Real.log_pos this
      linarith
    linarith
  have hm := IsingFK.magnetization_nonneg 2 hβ0
  exact (pow_left_inj₀ hm (yangMagnetization_nonneg β) two_ne_zero).mp hsq

/-- The three named hypotheses at every `β > β_c`. -/
def YangLatticeHypotheses : Prop :=
  StrongSzegoTheorem ∧
    ∀ β, ons_betaC < β → McCoyWuToeplitzIdentity β ∧ PlusStateRowClustering β

lemma ising2D_magnetization_eqOn_yang (H : YangLatticeHypotheses) :
    EqOn (Ising.magnetization 2) yangMagnetization (Ioi ons_betaC) :=
  fun _ hβ => ising2D_magnetization_eq_yang hβ H.1 (H.2 _ hβ).1 (H.2 _ hβ).2

lemma ising2D_magnetization_eventuallyEq_yang (H : YangLatticeHypotheses) :
    Ising.magnetization 2 =ᶠ[𝓝[>] ons_betaC] yangMagnetization :=
  eventuallyEq_nhdsWithin_of_eqOn (ising2D_magnetization_eqOn_yang H)

/-- **Lattice `β = 1/8` with amplitude** (conditional on `YangLatticeHypotheses`):
`m*(β) / (β - β_c)^{1/8} → 2^{7/16}` as `β → β_c⁺`, for the lattice plus-state magnetization. -/
theorem ising2D_magnetization_div_rpow_tendsto (H : YangLatticeHypotheses) :
    Tendsto (fun β => Ising.magnetization 2 β / (β - ons_betaC) ^ (1 / 8 : ℝ))
      (𝓝[>] ons_betaC) (𝓝 yangAmplitude) := by
  refine yangMagnetization_div_rpow_tendsto.congr' ?_
  filter_upwards [ising2D_magnetization_eventuallyEq_yang H] with β hβ
  rw [hβ]

/-- **Lattice `β = 1/8`, log form** (conditional on `YangLatticeHypotheses`):
`log m*(β) / log (β - β_c) → 1/8` as `β → β_c⁺`. -/
theorem ising2D_magnetization_log_div_log_tendsto (H : YangLatticeHypotheses) :
    Tendsto (fun β => Real.log (Ising.magnetization 2 β) / Real.log (β - ons_betaC))
      (𝓝[>] ons_betaC) (𝓝 (1 / 8)) := by
  refine yangMagnetization_log_div_log_tendsto.congr' ?_
  filter_upwards [ising2D_magnetization_eventuallyEq_yang H] with β hβ
  rw [hβ]

/-- Conditional on `YangLatticeHypotheses`, the lattice magnetization is positive above Onsager's
`β_c`, so the library's `Ising.betaC 2 = inf {β ≥ 0 | m*(β) > 0}` is at most Onsager's value. -/
theorem ising2D_betaC_le_ons_betaC (H : YangLatticeHypotheses) :
    Ising.betaC 2 ≤ ons_betaC := by
  have hc : 0 < ons_betaC := by
    unfold ons_betaC
    have : 1 < 1 + Real.sqrt 2 := by have := Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 2); linarith
    have := Real.log_pos this
    linarith
  have hbdd : BddBelow (Ising.positiveMagnetizationSet 2) := ⟨0, fun _ h => h.1⟩
  refine le_of_forall_gt_imp_ge_of_dense fun β hβ => ?_
  refine csInf_le hbdd ⟨by linarith, ?_⟩
  rw [ising2D_magnetization_eq_yang hβ H.1 (H.2 _ hβ).1 (H.2 _ hβ).2]
  exact yangMagnetization_pos hβ

end StatMech.Onsager
