/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.OddOrderVectors
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Fourier Decay in the Offset (piece 2d-5D-2)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
`angle.tex`, `sec:odd`, step (ii): the Fourier coefficients in the offset `A` of `χ(A) W(A,z)`
decay like `((1 + |i₁|)(1 + |i₂|))^{-2}`, uniformly on the rectangle, and are holomorphic in `z`
("integration by parts in the offset").

* `integral_phase_smul_eq`, `integral_phase_smul_eq_twice`: one-dimensional integration by parts on
  `[-2,2]` for a function vanishing at `±2`, valued in any complex Banach space `H`: the coefficient
  of `g` is `c_n` (resp. `c_n²`) times the coefficient of `g'` (resp. `g''`), `c_n = 2/(π i n)`.
* `OffsetDerivs f`: the partial derivatives `∂₁f, ∂₁²f, ∂₂f, ∂₂²f, ∂₂∂₁²f, ∂₂²∂₁²f` of
  `f : ℝ² → H` along coordinate lines, continuous, with `f, ∂₁f, ∂₂f, ∂₁²f, ∂₂∂₁²f` vanishing off
  the open square `(-2,2)²`. Only the mixed `(2,2)` derivative is needed, not order four.
* `norm_squareCoeff_le`: `‖(1/16) ∫_{[-2,2]²} e_i f‖ ≤ 4 M fourierWeight i` when
  `f, ∂₁²f, ∂₂²f, ∂₁²∂₂²f` are bounded by `M` (Fubini twice, then by parts in each variable; no
  periodic extension and no differentiation under the integral sign).
* `diffContOnCl_offsetCoeff`: the coefficient is holomorphic on the rectangle and continuous on its
  closure when each `χ(A) W(A,·)` is (parametric integral; Cauchy estimates on balls for the
  dominated derivative).
* `offsetFourierDecay_of_derivs`: **input (ii)** `OddOrder.OffsetFourierDecay χ W a Y (4M)` from
  the derivative data of `χ(A) W(A,z)` with a bound `M` uniform on the closed rectangle, plus
  holomorphy of `χ(A) W(A,·)`.

What remains a hypothesis is the physics input of Qiu's step: the `A`-derivatives of the outer
vectors `moveR`, `moveL` (each is `h^j` times outer vectors of differentiated tests, bounded through
`norm_moveR_le_uniform`). It is stated for the cutoff product as `OffsetDerivs` with a bound.

Following Qiu's proof (credit: Z. Qiu).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.OffsetFourierDecay

open Complex Set Filter Topology MeasureTheory Metric
open StatMech.Ising.Scaling.AngleCharts StatMech.Ising.Scaling.OddOrder
open StatMech.Ising.Scaling.SlabCost
open scoped Real

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-! ### The phase and one-dimensional integration by parts -/

/-- The phase `e^{-iπ n x / 2}` of the torus of period four. -/
noncomputable def phase (n : ℤ) (x : ℝ) : ℂ := Complex.exp (-(π * I / 2) * ((n : ℂ) * x))

theorem norm_phase (n : ℤ) (x : ℝ) : ‖phase n x‖ = 1 := by
  have : -(↑π * I / 2) * ((n : ℂ) * x) = ((-(π / 2 * n * x) : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [phase, this, Complex.norm_exp_ofReal_mul_I]

theorem hasDerivAt_phase (n : ℤ) (x : ℝ) :
    HasDerivAt (phase n) (-(π * I / 2 * n) * phase n x) x := by
  have h1 : HasDerivAt (fun y : ℝ => -(↑π * I / 2) * ((n : ℂ) * (y : ℂ)))
      (-(↑π * I / 2) * ((n : ℂ) * 1)) x :=
    ((hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul (n : ℂ)).const_mul _
  have := h1.cexp
  unfold phase
  convert this using 1
  ring

theorem continuous_phase (n : ℤ) : Continuous (phase n) :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_phase n x).continuousAt

/-- The by-parts factor `c_n = 2 / (π i n)`. -/
noncomputable def byParts (n : ℤ) : ℂ := 2 / (π * I * n)

theorem setIntegral_Icc_eq (F : ℝ → H) :
    ∫ x in Icc (-2 : ℝ) 2, F x = ∫ x in (-2 : ℝ)..2, F x := by
  rw [intervalIntegral.integral_of_le (by norm_num), integral_Icc_eq_integral_Ioc]

/-- **One integration by parts**: for `g` vanishing at `±2`, the `n`-th coefficient of `g` is
`c_n` times the `n`-th coefficient of `g'`. -/
theorem integral_phase_smul_eq [CompleteSpace H] {n : ℤ} (hn : n ≠ 0) {g g' : ℝ → H}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hg' : Continuous g') (ha : g (-2) = 0) (hb : g 2 = 0) :
    ∫ x in Icc (-2 : ℝ) 2, phase n x • g x =
      byParts n • ∫ x in Icc (-2 : ℝ) 2, phase n x • g' x := by
  set c : ℂ := -(π * I / 2 * n) with hc
  have hparts := intervalIntegral.integral_smul_deriv_eq_deriv_smul (a := -2) (b := 2)
    (u := phase n) (u' := fun x => c * phase n x) (v := g) (v' := g')
    (fun x _ => hasDerivAt_phase n x) (fun x _ => hg x)
    ((continuous_const.mul (continuous_phase n)).intervalIntegrable _ _)
    (hg'.intervalIntegrable _ _)
  simp only [ha, hb, smul_zero, sub_zero, zero_sub, mul_smul,
    intervalIntegral.integral_smul] at hparts
  rw [setIntegral_Icc_eq, setIntegral_Icc_eq, hparts, smul_neg, ← neg_smul, smul_smul]
  have hn' : (n : ℂ) ≠ 0 := Int.cast_ne_zero.2 hn
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  have : byParts n * -c = 1 := by
    rw [byParts, hc]; field_simp
  rw [neg_mul, ← mul_neg, this, one_smul]

/-- **Two integrations by parts**: `coeff g = c_n² coeff g''` when `g, g'` vanish at `±2`. -/
theorem integral_phase_smul_eq_twice [CompleteSpace H] {n : ℤ} (hn : n ≠ 0) {g g₁ g₂ : ℝ → H}
    (hg : ∀ x, HasDerivAt g (g₁ x) x) (hg₁ : ∀ x, HasDerivAt g₁ (g₂ x) x) (hc₁ : Continuous g₁)
    (hc₂ : Continuous g₂) (ha : g (-2) = 0) (hb : g 2 = 0) (ha₁ : g₁ (-2) = 0) (hb₁ : g₁ 2 = 0) :
    ∫ x in Icc (-2 : ℝ) 2, phase n x • g x =
      (byParts n * byParts n) • ∫ x in Icc (-2 : ℝ) 2, phase n x • g₂ x := by
  rw [integral_phase_smul_eq hn hg hc₁ ha hb, integral_phase_smul_eq hn hg₁ hc₂ ha₁ hb₁, smul_smul]

theorem norm_byParts_sq_le {n : ℤ} (hn : n ≠ 0) :
    ‖byParts n * byParts n‖ ≤ 2 * ((1 + |(n : ℝ)|) ^ 2)⁻¹ := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have hnorm : ‖byParts n‖ = 2 / (π * |(n : ℝ)|) := by
    rw [byParts, norm_div, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_intCast]
    simp [Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [norm_mul, hnorm]
  have hpi : 3 < π := Real.pi_gt_three
  have hpos : 0 < |(n : ℝ)| := by linarith
  rw [div_mul_div_comm, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : (1 + |(n : ℝ)|) ^ 2 ≤ 4 * |(n : ℝ)| ^ 2 := by nlinarith
  have h9 : 9 ≤ π * π := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h9 (sq_nonneg |(n : ℝ)|)]

/-! ### The coefficient on the square -/

/-- The closed square `[-2,2]²`. -/
def square : Set (ℝ × ℝ) := Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2

/-- The (unnormalized) Fourier coefficient on the square. -/
noncomputable def squareCoeff (f : ℝ × ℝ → H) (n : ℤ × ℤ) : H :=
  ∫ A in square, (phase n.1 A.1 * phase n.2 A.2) • f A

theorem isCompact_square : IsCompact square := isCompact_Icc.prod isCompact_Icc

theorem volume_real_square : (volume : Measure (ℝ × ℝ)).real square = 16 := by
  rw [measureReal_def, square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

theorem continuous_phase_prod (n : ℤ × ℤ) :
    Continuous fun A : ℝ × ℝ => phase n.1 A.1 * phase n.2 A.2 :=
  ((continuous_phase _).comp continuous_fst).mul ((continuous_phase _).comp continuous_snd)

theorem integrableOn_square {f : ℝ × ℝ → H} (hf : Continuous f) (n : ℤ × ℤ) :
    IntegrableOn (fun A => (phase n.1 A.1 * phase n.2 A.2) • f A) square :=
  ((continuous_phase_prod n).smul hf).continuousOn.integrableOn_compact isCompact_square

theorem norm_squareCoeff_le_of_le {f : ℝ × ℝ → H} {M : ℝ} (hM : ∀ A, ‖f A‖ ≤ M) (n : ℤ × ℤ) :
    ‖squareCoeff f n‖ ≤ 16 * M := by
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := square)
    (f := fun A => (phase n.1 A.1 * phase n.2 A.2) • f A) (C := M)
    isCompact_square.measure_lt_top (fun A _ => by
      rw [norm_smul, norm_mul, norm_phase, norm_phase, one_mul, one_mul]; exact hM A)
  rw [volume_real_square] at this
  rw [squareCoeff]; linarith

/-- Fubini with the first variable inside. -/
theorem squareCoeff_eq_iter_fst {f : ℝ × ℝ → H} (hf : Continuous f) (n : ℤ × ℤ) :
    squareCoeff f n = ∫ y in Icc (-2 : ℝ) 2, ∫ x in Icc (-2 : ℝ) 2,
      (phase n.1 x * phase n.2 y) • f (x, y) := by
  rw [squareCoeff, square, Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod]
  · rfl
  · rw [← Measure.volume_eq_prod]
    exact ((((continuous_phase_prod n).smul hf).comp continuous_swap).continuousOn
      ).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)

/-- Fubini with the second variable inside. -/
theorem squareCoeff_eq_iter_snd {f : ℝ × ℝ → H} (hf : Continuous f) (n : ℤ × ℤ) :
    squareCoeff f n = ∫ x in Icc (-2 : ℝ) 2, ∫ y in Icc (-2 : ℝ) 2,
      (phase n.1 x * phase n.2 y) • f (x, y) := by
  rw [squareCoeff, square, Measure.volume_eq_prod, setIntegral_prod]
  rw [← Measure.volume_eq_prod]
  exact integrableOn_square hf n

/-- By parts twice in the first variable. -/
theorem squareCoeff_eq_fst [CompleteSpace H] {n : ℤ × ℤ} (hn : n.1 ≠ 0) {g g₁ g₂ : ℝ × ℝ → H}
    (hc : Continuous g) (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hd : ∀ x y, HasDerivAt (fun s => g (s, y)) (g₁ (x, y)) x)
    (hd₁ : ∀ x y, HasDerivAt (fun s => g₁ (s, y)) (g₂ (x, y)) x)
    (hv : ∀ y, g (-2, y) = 0 ∧ g (2, y) = 0) (hv₁ : ∀ y, g₁ (-2, y) = 0 ∧ g₁ (2, y) = 0) :
    squareCoeff g n = (byParts n.1 * byParts n.1) • squareCoeff g₂ n := by
  rw [squareCoeff_eq_iter_fst hc, squareCoeff_eq_iter_fst hc₂, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
  have := integral_phase_smul_eq_twice (g := fun s => phase n.2 y • g (s, y))
    (g₁ := fun s => phase n.2 y • g₁ (s, y)) (g₂ := fun s => phase n.2 y • g₂ (s, y))
    hn (fun x => (hd x y).const_smul _)
    (fun x => (hd₁ x y).const_smul _)
    ((hc₁.comp (by fun_prop : Continuous fun s : ℝ => (s, y))).const_smul (phase n.2 y))
    ((hc₂.comp (by fun_prop : Continuous fun s : ℝ => (s, y))).const_smul (phase n.2 y))
    (by simp [(hv y).1]) (by simp [(hv y).2])
    (by simp [(hv₁ y).1]) (by simp [(hv₁ y).2])
  simpa only [mul_smul] using this

/-- By parts twice in the second variable. -/
theorem squareCoeff_eq_snd [CompleteSpace H] {n : ℤ × ℤ} (hn : n.2 ≠ 0) {g g₁ g₂ : ℝ × ℝ → H}
    (hc : Continuous g) (hc₁ : Continuous g₁) (hc₂ : Continuous g₂)
    (hd : ∀ x y, HasDerivAt (fun t => g (x, t)) (g₁ (x, y)) y)
    (hd₁ : ∀ x y, HasDerivAt (fun t => g₁ (x, t)) (g₂ (x, y)) y)
    (hv : ∀ x, g (x, -2) = 0 ∧ g (x, 2) = 0) (hv₁ : ∀ x, g₁ (x, -2) = 0 ∧ g₁ (x, 2) = 0) :
    squareCoeff g n = (byParts n.2 * byParts n.2) • squareCoeff g₂ n := by
  rw [squareCoeff_eq_iter_snd hc, squareCoeff_eq_iter_snd hc₂, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  have := integral_phase_smul_eq_twice (g := fun t => phase n.1 x • g (x, t))
    (g₁ := fun t => phase n.1 x • g₁ (x, t)) (g₂ := fun t => phase n.1 x • g₂ (x, t))
    hn (fun y => (hd x y).const_smul _)
    (fun y => (hd₁ x y).const_smul _)
    ((hc₁.comp (by fun_prop : Continuous fun t : ℝ => (x, t))).const_smul (phase n.1 x))
    ((hc₂.comp (by fun_prop : Continuous fun t : ℝ => (x, t))).const_smul (phase n.1 x))
    (by simp [(hv x).1]) (by simp [(hv x).2])
    (by simp [(hv₁ x).1]) (by simp [(hv₁ x).2])
  simpa only [mul_smul, smul_comm (phase n.1 x) (phase n.2 _)] using this

/-! ### Derivative data and the decay bound -/

/-- Partial derivatives of `f : ℝ² → H` along coordinate lines up to the mixed order `(2,2)`, all
continuous, with `f, ∂₁f, ∂₂f, ∂₁²f, ∂₂∂₁²f` vanishing off the open square `(-2,2)²` (the support
condition of the cutoff `χ`). -/
structure OffsetDerivs (f : ℝ × ℝ → H) where
  /-- `∂₁ f` -/
  f1 : ℝ × ℝ → H
  /-- `∂₁² f` -/
  f11 : ℝ × ℝ → H
  /-- `∂₂ f` -/
  f2 : ℝ × ℝ → H
  /-- `∂₂² f` -/
  f22 : ℝ × ℝ → H
  /-- `∂₂ ∂₁² f` -/
  f112 : ℝ × ℝ → H
  /-- `∂₂² ∂₁² f` -/
  f1122 : ℝ × ℝ → H
  cont : Continuous f
  cont1 : Continuous f1
  cont11 : Continuous f11
  cont2 : Continuous f2
  cont22 : Continuous f22
  cont112 : Continuous f112
  cont1122 : Continuous f1122
  d1 : ∀ x y, HasDerivAt (fun s => f (s, y)) (f1 (x, y)) x
  d11 : ∀ x y, HasDerivAt (fun s => f1 (s, y)) (f11 (x, y)) x
  d2 : ∀ x y, HasDerivAt (fun t => f (x, t)) (f2 (x, y)) y
  d22 : ∀ x y, HasDerivAt (fun t => f2 (x, t)) (f22 (x, y)) y
  d112 : ∀ x y, HasDerivAt (fun t => f11 (x, t)) (f112 (x, y)) y
  d1122 : ∀ x y, HasDerivAt (fun t => f112 (x, t)) (f1122 (x, y)) y
  vanish : ∀ A ∉ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2,
    f A = 0 ∧ f1 A = 0 ∧ f2 A = 0 ∧ f11 A = 0 ∧ f112 A = 0

/-- The four derivative combinations bounded by `M`. -/
def OffsetDerivs.Bound {f : ℝ × ℝ → H} (d : OffsetDerivs f) (M : ℝ) : Prop :=
  ∀ A, ‖f A‖ ≤ M ∧ ‖d.f11 A‖ ≤ M ∧ ‖d.f22 A‖ ≤ M ∧ ‖d.f1122 A‖ ≤ M

theorem not_mem_open_square_fst (y : ℝ) {x : ℝ} (hx : x = -2 ∨ x = 2) :
    (x, y) ∉ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 := by
  rintro ⟨⟨h1, h2⟩, -⟩; rcases hx with rfl | rfl <;> linarith

theorem not_mem_open_square_snd (x : ℝ) {y : ℝ} (hy : y = -2 ∨ y = 2) :
    (x, y) ∉ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 := by
  rintro ⟨-, ⟨h1, h2⟩⟩; rcases hy with rfl | rfl <;> linarith

/-- **Fourier decay on the square** (Qiu: integration by parts in the offset):
`‖(1/16) ∫_{[-2,2]²} e_n f‖ ≤ 4 M ((1 + |n₁|)(1 + |n₂|))^{-2}`. -/
theorem norm_squareCoeff_le [CompleteSpace H] {f : ℝ × ℝ → H} (d : OffsetDerivs f) {M : ℝ}
    (hM : d.Bound M) (n : ℤ × ℤ) :
    ‖((1 : ℂ) / 16) • squareCoeff f n‖ ≤ 4 * M * fourierWeight n := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0).1
  have v1 := fun y => And.intro (d.vanish _ (not_mem_open_square_fst y (Or.inl rfl)))
    (d.vanish _ (not_mem_open_square_fst y (Or.inr rfl)))
  have v2 := fun x => And.intro (d.vanish _ (not_mem_open_square_snd x (Or.inl rfl)))
    (d.vanish _ (not_mem_open_square_snd x (Or.inr rfl)))
  -- by parts in the first variable: `f ↦ ∂₁² f`
  have e1 (hn : n.1 ≠ 0) := squareCoeff_eq_fst hn d.cont d.cont1 d.cont11 d.d1 d.d11
    (fun y => ⟨(v1 y).1.1, (v1 y).2.1⟩) (fun y => ⟨(v1 y).1.2.1, (v1 y).2.2.1⟩)
  -- by parts in the second variable: `f ↦ ∂₂² f` and `∂₁² f ↦ ∂₂²∂₁² f`
  have e2 (hn : n.2 ≠ 0) := squareCoeff_eq_snd hn d.cont d.cont2 d.cont22 d.d2 d.d22
    (fun x => ⟨(v2 x).1.1, (v2 x).2.1⟩) (fun x => ⟨(v2 x).1.2.2.1, (v2 x).2.2.2.1⟩)
  have e12 (hn : n.2 ≠ 0) := squareCoeff_eq_snd hn d.cont11 d.cont112 d.cont1122 d.d112 d.d1122
    (fun x => ⟨(v2 x).1.2.2.2.1, (v2 x).2.2.2.2.1⟩)
    (fun x => ⟨(v2 x).1.2.2.2.2, (v2 x).2.2.2.2.2⟩)
  have w1 : ∀ m : ℤ, 0 ≤ ((1 + |(m : ℝ)|) ^ 2)⁻¹ := fun m => by positivity
  have w1le : ∀ m : ℤ, ((1 + |(m : ℝ)|) ^ 2)⁻¹ ≤ 1 := fun m =>
    inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [abs_nonneg (m : ℝ)]))
  have hsq : ‖((1 : ℂ) / 16)‖ = 1 / 16 := by norm_num
  rw [norm_smul, hsq, fourierWeight]
  by_cases h1 : n.1 = 0 <;> by_cases h2 : n.2 = 0
  · have := norm_squareCoeff_le_of_le (fun A => (hM A).1) n
    rw [h1, h2]; simp only [Int.cast_zero, abs_zero, add_zero, one_pow, inv_one, mul_one]
    nlinarith
  · rw [e2 h2, norm_smul]
    have hb := norm_byParts_sq_le h2
    have := norm_squareCoeff_le_of_le (fun A => (hM A).2.2.1) n
    rw [h1]; simp only [Int.cast_zero, abs_zero, add_zero, one_pow, inv_one, one_mul]
    have := mul_le_mul hb this (norm_nonneg _) (by positivity)
    nlinarith [w1 n.2]
  · rw [e1 h1, norm_smul]
    have hb := norm_byParts_sq_le h1
    have := norm_squareCoeff_le_of_le (fun A => (hM A).2.1) n
    rw [h2]; simp only [Int.cast_zero, abs_zero, add_zero, one_pow, inv_one, mul_one]
    have := mul_le_mul hb this (norm_nonneg _) (by positivity)
    nlinarith [w1 n.1]
  · rw [e1 h1, e12 h2, norm_smul, norm_smul]
    have hb1 := norm_byParts_sq_le h1
    have hb2 := norm_byParts_sq_le h2
    have := norm_squareCoeff_le_of_le (fun A => (hM A).2.2.2) n
    have h3 := mul_le_mul hb2 this (norm_nonneg _) (by positivity)
    have h4 := mul_le_mul hb1 h3 (by positivity) (by positivity)
    have : 1 / 16 * (2 * ((1 + |(n.1 : ℝ)|) ^ 2)⁻¹ * (2 * ((1 + |(n.2 : ℝ)|) ^ 2)⁻¹ * (16 * M))) =
        4 * M * (((1 + |(n.1 : ℝ)|) ^ 2)⁻¹ * ((1 + |(n.2 : ℝ)|) ^ 2)⁻¹) := by ring
    nlinarith

/-! ### The offset coefficient -/

section Offset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem offsetCoeff_eq (χ : ℝ × ℝ → ℝ) (W : ℝ × ℝ → ℂ → E) (i : ℤ × ℤ) (z : ℂ) :
    offsetCoeff χ W i z = ((1 : ℂ) / 16) • squareCoeff (fun A => (χ A : ℂ) • W A z) i := by
  rw [offsetCoeff, squareCoeff, square]
  congr 2; ext A
  rw [phase, phase, ← Complex.exp_add]
  congr 2; ring

/-- The closed rectangle. -/
def closedRect (a Y : ℝ) : Set ℂ := {z | |z.re| ≤ a ∧ |z.im| ≤ Y}

theorem closure_rect_subset (a Y : ℝ) : closure (rect a Y) ⊆ closedRect a Y := by
  refine closure_minimal (fun z hz => ?_) ?_
  · simp only [rect, mem_reProdIm, mem_Ioo] at hz
    exact ⟨abs_le.2 ⟨hz.1.1.le, hz.1.2.le⟩, abs_le.2 ⟨hz.2.1.le, hz.2.2.le⟩⟩
  · exact (isClosed_le (continuous_abs.comp continuous_re) continuous_const).inter
      (isClosed_le (continuous_abs.comp continuous_im) continuous_const)

theorem isOpen_rect (a Y : ℝ) : IsOpen (rect a Y) := isOpen_Ioo.reProdIm isOpen_Ioo

/-- **Holomorphy of the offset coefficient**: if every `F A = χ(A) W(A,·)` is holomorphic on the
rectangle and continuous on its closure, continuous in `A` and bounded by `M` on the closed
rectangle, then the coefficient is too (parametric integral; the `z`-derivative is dominated
through the Cauchy estimate on balls). -/
theorem diffContOnCl_offsetCoeff {χ : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℂ → E} {a Y M : ℝ}
    (hhol : ∀ A, DiffContOnCl ℂ (fun z => (χ A : ℂ) • W A z) (rect a Y))
    (hcont : ∀ z ∈ closedRect a Y, Continuous fun A => (χ A : ℂ) • W A z)
    (hM : ∀ z ∈ closedRect a Y, ∀ A, ‖(χ A : ℂ) • W A z‖ ≤ M) (i : ℤ × ℤ) :
    DiffContOnCl ℂ (offsetCoeff χ W i) (rect a Y) := by
  set e : ℝ × ℝ → ℂ := fun A =>
    Complex.exp (-(π * I / 2) * ((i.1 : ℂ) * A.1 + (i.2 : ℂ) * A.2)) with he
  have he1 : ∀ A, ‖e A‖ = 1 := fun A => by
    have : e A = phase i.1 A.1 * phase i.2 A.2 := by
      rw [he, phase, phase, ← Complex.exp_add]; ring_nf
    rw [this, norm_mul, norm_phase, norm_phase, one_mul]
  have hec : Continuous e := by
    have : e = fun A => phase i.1 A.1 * phase i.2 A.2 := by
      ext A; rw [he, phase, phase, ← Complex.exp_add]; ring_nf
    rw [this]; exact continuous_phase_prod i
  set F : ℂ → ℝ × ℝ → E := fun z A => e A • ((χ A : ℂ) • W A z) with hF
  have hcoeff : offsetCoeff χ W i = fun z => ((1 : ℂ) / 16) • ∫ A in square, F z A := by
    ext z; rfl
  have hμ : volume square < ⊤ := isCompact_square.measure_lt_top
  have hFc : ∀ z ∈ closedRect a Y, Continuous (F z) := fun z hz => hec.smul (hcont z hz)
  have hFb : ∀ z ∈ closedRect a Y, ∀ A, ‖F z A‖ ≤ M := fun z hz A => by
    rw [hF, norm_smul, he1, one_mul]; exact hM z hz A
  rw [hcoeff]
  refine ⟨?_, ?_⟩
  · -- holomorphy on the open rectangle
    intro z₀ hz₀
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_rect a Y) z₀ hz₀
    set r := ε / 2 with hr
    have hr0 : 0 < r := by positivity
    have hsub : ∀ z ∈ ball z₀ r, closedBall z r ⊆ rect a Y := fun z hz w hw => hball (by
      rw [mem_ball] at hz ⊢; rw [mem_closedBall] at hw
      linarith [dist_triangle w z z₀])
    have hin : ∀ w ∈ rect a Y, w ∈ closedRect a Y := fun w hw =>
      closure_rect_subset a Y (subset_closure hw)
    have hderiv : ∀ A, ∀ z ∈ rect a Y,
        HasDerivAt (fun w => F w A) (e A • deriv (fun w => (χ A : ℂ) • W A w) z) z :=
      fun A z hz => (((hhol A).differentiableOn.differentiableAt
        ((isOpen_rect a Y).mem_nhds hz)).hasDerivAt).const_smul (e A)
    set F' : ℂ → ℝ × ℝ → E := fun z A => e A • deriv (fun w => (χ A : ℂ) • W A w) z
    -- measurability of the derivative: a limit of difference quotients
    have hF'meas : AEStronglyMeasurable (F' z₀) (volume.restrict square) := by
      set w : ℕ → ℂ := fun k => z₀ + ((r / ((k : ℝ) + 2) : ℝ) : ℂ) with hw
      have hwr : ∀ k, w k ∈ ball z₀ r := fun k => by
        rw [mem_ball, dist_eq_norm, hw, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (by positivity), div_lt_iff₀ (by positivity)]
        nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
      have hwt : Tendsto w atTop (𝓝[≠] z₀) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
        · have h0 : Tendsto (fun k : ℕ => r / ((k : ℝ) + 2)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
          have := (tendsto_const_nhds (x := z₀)).add ((continuous_ofReal.tendsto 0).comp h0)
          simpa [hw, Function.comp_def] using this
        · simp only [mem_compl_iff, mem_singleton_iff, hw, add_eq_left, ofReal_eq_zero]
          positivity
      refine aestronglyMeasurable_of_tendsto_ae atTop
        (f := fun k A => slope (fun w => F w A) z₀ (w k)) (fun k => ?_) ?_
      · have hc1 := hFc (w k) (hin _ (hball (ball_subset_ball (by linarith) (hwr k))))
        have hc0 := hFc z₀ (hin _ hz₀)
        simp only [slope_def_module]
        exact (continuous_const.smul (hc1.sub hc0)).aestronglyMeasurable
      · exact Eventually.of_forall fun A =>
          ((hasDerivAt_iff_tendsto_slope.1 (hderiv A z₀ hz₀)).comp hwt)
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ)
      (μ := volume.restrict square) (F := F) (F' := F') (x₀ := z₀) (bound := fun _ => M / r)
      (ball_mem_nhds z₀ hr0)
      (Filter.eventually_of_mem ((isOpen_rect a Y).mem_nhds hz₀) fun z hz =>
        (hFc z (hin z hz)).aestronglyMeasurable)
      ?_ hF'meas ?_ ?_ ?_
    · exact ((hd.2.differentiableAt.const_smul ((1 : ℂ) / 16))).differentiableWithinAt
    · exact ((hFc z₀ (hin _ hz₀)).continuousOn).integrableOn_compact isCompact_square
    · refine Eventually.of_forall fun A z hz => ?_
      have hcb := (hhol A).differentiableOn.diffContOnCl_ball (hsub z hz)
      have := norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hcb (fun w hw =>
        hM w (hin _ (hsub z hz (sphere_subset_closedBall hw))) A)
      simp only [F', norm_smul, he1, one_mul]; exact this
    · exact integrableOn_const hμ.ne
    · exact Eventually.of_forall fun A z hz =>
        hderiv A z (hball (ball_subset_ball (by linarith) hz))
  · -- continuity on the closure
    refine (continuousOn_of_dominated (bound := fun _ => M) (fun z hz => ?_)
      (fun z hz => Eventually.of_forall fun A => hFb z (closure_rect_subset a Y hz) A)
      (integrableOn_const hμ.ne) (Eventually.of_forall fun A => ?_)).const_smul _
    · exact (hFc z (closure_rect_subset a Y hz)).aestronglyMeasurable
    · exact ((hhol A).continuousOn).const_smul (e A)

/-- **Input (ii) of eq. `(one)` from derivative data** (Qiu: "integration by parts in the
offset"): if on the closed rectangle the cutoff product `χ(A) W(A,z)` has derivative data up to
the mixed order `(2,2)` bounded by `M`, and is holomorphic in `z`, then
`OffsetFourierDecay χ W a Y (4 M)`. -/
theorem offsetFourierDecay_of_derivs [CompleteSpace E] {χ : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℂ → E}
    {a Y M : ℝ}
    (hd : ∀ z ∈ closedRect a Y,
      ∃ d : OffsetDerivs (fun A => (χ A : ℂ) • W A z), d.Bound M)
    (hhol : ∀ A, DiffContOnCl ℂ (fun z => (χ A : ℂ) • W A z) (rect a Y)) :
    OffsetFourierDecay χ W a Y (4 * M) := by
  intro i
  refine ⟨diffContOnCl_offsetCoeff hhol (fun z hz => (hd z hz).choose.cont)
    (fun z hz A => ((hd z hz).choose_spec A).1) i, fun z hre him => ?_⟩
  obtain ⟨d, hb⟩ := hd z ⟨hre, him⟩
  rw [offsetCoeff_eq]
  exact norm_squareCoeff_le d hb i

theorem closedRect_subset_rect {a' Y' a₁ Y₀ : ℝ} (ha : a' < a₁) (hY : Y' < Y₀) :
    closedRect a' Y' ⊆ rect a₁ Y₀ := fun z hz => by
  simp only [rect, mem_reProdIm, mem_Ioo]
  obtain ⟨h1, h2⟩ := hz
  exact ⟨⟨by linarith [neg_abs_le z.re], by linarith [le_abs_self z.re]⟩,
    ⟨by linarith [neg_abs_le z.im], by linarith [le_abs_self z.im]⟩⟩

/-- Holomorphy of the cutoff product from holomorphy of `W(A,·)` where `χ(A) ≠ 0`. -/
theorem diffContOnCl_cutoff {χ : ℝ × ℝ → ℝ} {W : ℝ × ℝ → ℂ → E} {a' Y' a₁ Y₀ : ℝ}
    (ha : a' < a₁) (hY : Y' < Y₀)
    (hW : ∀ A, χ A ≠ 0 → DifferentiableOn ℂ (W A) (rect a₁ Y₀)) (A : ℝ × ℝ) :
    DiffContOnCl ℂ (fun z => (χ A : ℂ) • W A z) (rect a' Y') := by
  by_cases hχ : χ A = 0
  · simp only [hχ, ofReal_zero, zero_smul]; exact diffContOnCl_const
  · exact (((hW A hχ).const_smul (χ A : ℂ)).mono
      ((closure_rect_subset a' Y').trans (closedRect_subset_rect ha hY))).diffContOnCl

variable {S : E →L[ℂ] E} {U : ℝ → E →L[ℂ] E} {V : ℂ → E} {a a₁ C c Y₀ h : ℝ}

/-- **Input (ii) for the right outer vector of eq. `(move)`**: for a cutoff `χ` supported in
`|A_t| ≤ 1`, on a slightly smaller rectangle `|Re z| ≤ a' < a₁`, `|Im z| ≤ Y' < Y₀`, holomorphy is
`differentiableOn_moveR` and the only remaining input is the derivative data of `χ(B) W⁺(B,z)` in
the offset up to the mixed order `(2,2)`, bounded by `M` (Qiu: each displacement derivative is `h`
times outer vectors of differentiated tests). -/
theorem offsetFourierDecay_moveR [CompleteSpace E] (hV : StripVector S a C c V)
    (hU : TangentialShift S U) (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a)
    (hh : 0 ≤ h) (h3 : 3 * h < rectRate a a₁ c Y₀) {χ : ℝ × ℝ → ℝ}
    (hχ : ∀ A, χ A ≠ 0 → |A.1| ≤ 1) {a' Y' M : ℝ} (ha' : a' < a₁) (hY' : Y' < Y₀)
    (hd : ∀ z ∈ closedRect a' Y',
      ∃ d : OffsetDerivs (fun B => (χ B : ℂ) • moveR S U V h B z), d.Bound M) :
    OffsetFourierDecay χ (moveR S U V h) a' Y' (4 * M) :=
  offsetFourierDecay_of_derivs hd (diffContOnCl_cutoff ha' hY' fun B hB =>
    differentiableOn_moveR hV hU ha hc ha₁ ha₁a hh h3 (hχ B hB))

/-- **Input (ii) for the left outer vector of eq. `(move)`** (as `offsetFourierDecay_moveR`). -/
theorem offsetFourierDecay_moveL [CompleteSpace E] (hV : StripVector S a C c V)
    (hU : TangentialShift S U) (ha : 0 < a) (hc : 0 ≤ c) (ha₁ : 0 ≤ a₁) (ha₁a : a₁ ≤ a)
    (hh : 0 ≤ h) (h3 : 3 * h < rectRate a a₁ c Y₀) {χ : ℝ × ℝ → ℝ}
    (hχ : ∀ A, χ A ≠ 0 → |A.1| ≤ 1) {a' Y' M : ℝ} (ha' : a' < a₁) (hY' : Y' < Y₀)
    (hd : ∀ z ∈ closedRect a' Y',
      ∃ d : OffsetDerivs (fun A => (χ A : ℂ) • moveL S U V h A z), d.Bound M) :
    OffsetFourierDecay χ (moveL S U V h) a' Y' (4 * M) :=
  offsetFourierDecay_of_derivs hd (diffContOnCl_cutoff ha' hY' fun A hA =>
    differentiableOn_moveL hV hU ha hc ha₁ ha₁a hh h3 (hχ A hA))

end Offset

end StatMech.Ising.Scaling.OffsetFourierDecay
