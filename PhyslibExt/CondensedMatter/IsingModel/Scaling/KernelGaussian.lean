/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.CondensedMatter.IsingModel.Scaling.TorusFourierDecay
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Gaussian Factor of Eq. `(kbound)` (rung 4)

Z. Qiu, *Universal rotational invariance of three-dimensional spin models* (arXiv:2612.26587),
Section `sec:two`. The kernel `K(A,B) = η(u/R) b_z(u) P(t-4h) U(v)` of eq. `(kernel)` carries the
weight `b_z(u) = g(log u - log sin z)/u` with a Gaussian density `g`, and eq. `(kbound)` reads
`‖K_{p,q}‖ ≤ C_l (1+|p|+|q|)^{-l} R^{-1} exp(-c (log R - Y)^2)`, `Y = |Im z|`, because
"`|sin z| ≍ e^Y`, the imaginary part of its logarithm stays bounded, and `h/u` is bounded. The
Gaussian absorbs the polynomials from differentiation."

This file proves exactly that, for the unnormalized Gaussian `gaussC σ m w = exp(-(w-m)²/(2σ²))`
(the normalization of `g` is a constant):

* `norm_sin_sq`: `‖sin z‖² = sin² x + sinh² y`; `exp_abs_im_div_four_le_norm_sin`,
  `norm_sin_le_exp_abs_im`: `e^{|y|}/4 ≤ ‖sin z‖ ≤ e^{|y|}` for `|y| ≥ 1`;
* `norm_gaussC`, `norm_gaussC_le`: `‖g(w)‖ ≤ exp((Im w)²/(2σ²)) exp(-(Re w - m)²/(2σ²))`;
* `one_add_sq_pow_mul_exp_le`: `(1+a²)^j e^{-c a²} ≤ 2^j (1 + j! (2/c)^j) e^{-(c/2) a²}`;
* `kernelWeight_le`: the differentiated weight `(1+‖w-m‖²)^l ‖g(w)‖/u`, `w = log u - log sin z`,
  is `≤ C R⁻¹ exp(-(log R - |Im z|)²/(8σ²))` for `u ∈ [R/κ, κR]`, `|Im z| ≥ 1`;
* `kbound`: eq. `(kbound)` for the torus coefficients (rung 2, `TorusFourierDecay`) of any `F`
  satisfying the rung-3 derivative hypothesis `KernelDerivBound` (pointwise domination of `F` and
  of `D^l F` by `D` times that weight).
-/

@[expose] public section

namespace StatMech.Ising.Scaling.KernelGaussian

open Complex Real Set
open StatMech.Ising.Scaling.TorusFourierDecay

/-! ### `|sin z| ≍ e^{|Im z|}` -/

theorem norm_sin_sq (z : ℂ) : ‖Complex.sin z‖ ^ 2 = Real.sin z.re ^ 2 + Real.sinh z.im ^ 2 := by
  have hz : z = (z.re : ℂ) + (z.im : ℂ) * I := (re_add_im z).symm
  rw [hz, sin_add_mul_I, ← ofReal_sin, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sinh,
    Complex.sq_norm, normSq_apply]
  simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, add_im, mul_im]
  simp only [mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add]
  have h1 := Real.sin_sq_add_cos_sq z.re
  have h2 := Real.cosh_sq z.im
  simp only [re_add_im] at *
  nlinarith [h1, h2]

theorem sinh_abs_le_norm_sin (z : ℂ) : Real.sinh |z.im| ≤ ‖Complex.sin z‖ := by
  have h := norm_sin_sq z
  rw [← Real.abs_sinh]
  have : |Real.sinh z.im| ^ 2 ≤ ‖Complex.sin z‖ ^ 2 := by
    rw [h, sq_abs]; nlinarith [sq_nonneg (Real.sin z.re)]
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) (norm_nonneg _) two_ne_zero).1 this

theorem norm_sin_le_exp_abs_im (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  have h := norm_sin_sq z
  have hc : Real.cosh z.im ^ 2 = Real.sinh z.im ^ 2 + 1 := Real.cosh_sq z.im
  have hsin : Real.sin z.re ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have hle : ‖Complex.sin z‖ ^ 2 ≤ Real.cosh z.im ^ 2 := by rw [h, hc]; linarith
  have hcpos : 0 ≤ Real.cosh z.im := (Real.cosh_pos _).le
  have h1 : ‖Complex.sin z‖ ≤ Real.cosh z.im :=
    (pow_le_pow_iff_left₀ (norm_nonneg _) hcpos two_ne_zero).1 hle
  refine h1.trans ?_
  rw [← Real.cosh_abs, Real.cosh_eq]
  have : Real.exp (-|z.im|) ≤ Real.exp |z.im| :=
    Real.exp_le_exp.2 (by linarith [abs_nonneg z.im])
  linarith

theorem exp_abs_im_div_four_le_norm_sin {z : ℂ} (hY : 1 ≤ |z.im|) :
    Real.exp |z.im| / 4 ≤ ‖Complex.sin z‖ := by
  refine le_trans ?_ (sinh_abs_le_norm_sin z)
  rw [Real.sinh_eq]
  have h2 : Real.exp (-|z.im|) ≤ Real.exp |z.im| / 2 := by
    have hm : Real.exp (-|z.im|) * Real.exp |z.im| = 1 := by
      rw [← Real.exp_add]; simp
    have he : Real.exp 2 ≤ Real.exp |z.im| * Real.exp |z.im| := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h7 : (2 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp 2; linarith
    have hpos := Real.exp_pos |z.im|
    nlinarith
  linarith

theorem abs_log_norm_sin_sub_le {z : ℂ} (hY : 1 ≤ |z.im|) :
    abs (Real.log ‖Complex.sin z‖ - |z.im|) ≤ Real.log 4 := by
  have hl := exp_abs_im_div_four_le_norm_sin hY
  have hu := norm_sin_le_exp_abs_im z
  have hp : 0 < Real.exp |z.im| / 4 := by positivity
  have hs : 0 < ‖Complex.sin z‖ := hp.trans_le hl
  rw [abs_le]
  constructor
  · have := Real.log_le_log hp hl
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at this
    linarith
  · have := Real.log_le_log hs hu
    rw [Real.log_exp] at this
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith

theorem sin_ne_zero_of_one_le {z : ℂ} (hY : 1 ≤ |z.im|) : Complex.sin z ≠ 0 := by
  intro h
  have := exp_abs_im_div_four_le_norm_sin hY
  rw [h, norm_zero] at this
  have : 0 < Real.exp |z.im| / 4 := by positivity
  linarith

/-! ### The complex Gaussian -/

/-- The unnormalized Gaussian `w ↦ exp(-(w-m)²/(2σ²))`, holomorphic in `w`. -/
noncomputable def gaussC (σ m : ℝ) (w : ℂ) : ℂ := cexp (-((w - m) ^ 2) / (2 * σ ^ 2))

theorem norm_gaussC (σ m : ℝ) (w : ℂ) :
    ‖gaussC σ m w‖ = Real.exp (-((w.re - m) ^ 2 - w.im ^ 2) / (2 * σ ^ 2)) := by
  rw [gaussC, Complex.norm_exp]
  congr 1
  have h2 : ((2 : ℂ) * (σ : ℂ) ^ 2) = ((2 * σ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h2, Complex.div_ofReal_re]
  congr 1
  simp [sq]

theorem norm_gaussC_le (σ m : ℝ) (w : ℂ) :
    ‖gaussC σ m w‖ ≤
      Real.exp (w.im ^ 2 / (2 * σ ^ 2)) * Real.exp (-(w.re - m) ^ 2 / (2 * σ ^ 2)) := by
  rw [norm_gaussC, ← Real.exp_add]
  apply le_of_eq
  congr 1
  ring

/-! ### The Gaussian absorbs polynomials -/

theorem one_add_sq_pow_mul_exp_le {c : ℝ} (hc : 0 < c) (j : ℕ) (a : ℝ) :
    (1 + a ^ 2) ^ j * Real.exp (-c * a ^ 2) ≤
      2 ^ j * (1 + j.factorial * (2 / c) ^ j) * Real.exp (-(c / 2) * a ^ 2) := by
  have ha : 0 ≤ a ^ 2 := sq_nonneg a
  -- `(a²)^j ≤ j! (2/c)^j e^{(c/2) a²}`
  have hpow : (a ^ 2) ^ j ≤ j.factorial * (2 / c) ^ j * Real.exp (c / 2 * a ^ 2) := by
    have h := Real.pow_div_factorial_le_exp (x := c / 2 * a ^ 2) (by positivity) j
    have hf : (0 : ℝ) < j.factorial := by exact_mod_cast Nat.factorial_pos j
    rw [div_le_iff₀ hf, mul_pow] at h
    have hcj : 0 < (c / 2) ^ j := by positivity
    calc (a ^ 2) ^ j = ((c / 2) ^ j * (a ^ 2) ^ j) / (c / 2) ^ j := by field_simp
      _ ≤ (Real.exp (c / 2 * a ^ 2) * j.factorial) / (c / 2) ^ j := by gcongr
      _ = j.factorial * (2 / c) ^ j * Real.exp (c / 2 * a ^ 2) := by
          rw [div_pow, div_pow]
          field_simp
  -- `(1+a²)^j ≤ 2^j (1 + (a²)^j)`
  have hsplit : (1 + a ^ 2) ^ j ≤ 2 ^ j * (1 + (a ^ 2) ^ j) := by
    rcases le_total (a ^ 2) 1 with h | h
    · calc (1 + a ^ 2) ^ j ≤ 2 ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
        _ ≤ 2 ^ j * (1 + (a ^ 2) ^ j) := le_mul_of_one_le_right (by positivity)
            (by linarith [pow_nonneg ha j])
    · calc (1 + a ^ 2) ^ j ≤ (2 * a ^ 2) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
        _ = 2 ^ j * (a ^ 2) ^ j := mul_pow _ _ _
        _ ≤ 2 ^ j * (1 + (a ^ 2) ^ j) := by gcongr; linarith
  have he : Real.exp (-c * a ^ 2) = Real.exp (-(c / 2) * a ^ 2) * Real.exp (-(c / 2) * a ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  have hE1 : Real.exp (-(c / 2) * a ^ 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hE2 : Real.exp (c / 2 * a ^ 2) * Real.exp (-(c / 2) * a ^ 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have hpe : 0 < Real.exp (-(c / 2) * a ^ 2) := Real.exp_pos _
  calc (1 + a ^ 2) ^ j * Real.exp (-c * a ^ 2)
      ≤ 2 ^ j * (1 + (a ^ 2) ^ j) * Real.exp (-c * a ^ 2) :=
        mul_le_mul_of_nonneg_right hsplit (Real.exp_pos _).le
    _ = 2 ^ j * (Real.exp (-(c / 2) * a ^ 2) + (a ^ 2) ^ j * Real.exp (-(c / 2) * a ^ 2))
          * Real.exp (-(c / 2) * a ^ 2) := by rw [he]; ring
    _ ≤ 2 ^ j * (1 + j.factorial * (2 / c) ^ j) * Real.exp (-(c / 2) * a ^ 2) := by
        have hXY : Real.exp (-(c / 2) * a ^ 2) + (a ^ 2) ^ j * Real.exp (-(c / 2) * a ^ 2)
            ≤ 1 + j.factorial * (2 / c) ^ j := by
          have hY : (a ^ 2) ^ j * Real.exp (-(c / 2) * a ^ 2) ≤ j.factorial * (2 / c) ^ j := by
            calc (a ^ 2) ^ j * Real.exp (-(c / 2) * a ^ 2)
                ≤ (j.factorial * (2 / c) ^ j * Real.exp (c / 2 * a ^ 2)) *
                    Real.exp (-(c / 2) * a ^ 2) := mul_le_mul_of_nonneg_right hpow hpe.le
              _ = j.factorial * (2 / c) ^ j := by rw [mul_assoc _ (Real.exp _), hE2, mul_one]
          linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hXY (by positivity)) hpe.le

/-- `(a+e)² ≥ a²/2 - e²`. -/
theorem sq_add_ge (a e : ℝ) : a ^ 2 / 2 - e ^ 2 ≤ (a + e) ^ 2 := by
  nlinarith [sq_nonneg (a + 2 * e)]

/-! ### The differentiated weight of `b_z` -/

/-- The weight `w = log u - log sin z` of `b_z(u) = g(w)/u`. -/
noncomputable def logArg (u : ℝ) (z : ℂ) : ℂ := (Real.log u : ℂ) - Complex.log (Complex.sin z)

/-- `(1+‖w-m‖²)^l ‖g(w)‖/u`: the size of `b_z(u)` with `l` differentiations. -/
noncomputable def kernelWeight (σ m : ℝ) (l : ℕ) (u : ℝ) (z : ℂ) : ℝ :=
  (1 + ‖logArg u z - m‖ ^ 2) ^ l * ‖gaussC σ m (logArg u z)‖ / u

/-- The constant of `kernelWeight_le`. -/
noncomputable def weightConst (σ m κ : ℝ) (l : ℕ) : ℝ :=
  κ * (1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
    (2 ^ l * (1 + l.factorial * (2 / (1 / (2 * σ ^ 2))) ^ l)) *
    Real.exp ((Real.log κ + Real.log 4 + |m|) ^ 2 / (4 * σ ^ 2))

theorem weightConst_nonneg (σ m : ℝ) {κ : ℝ} (hκ : 0 ≤ κ) (l : ℕ) : 0 ≤ weightConst σ m κ l := by
  unfold weightConst; positivity

/-- **The Gaussian factor of `(kbound)`**: for `u ∈ [R/κ, κR]` and `|Im z| ≥ 1`,
`(1+‖w-m‖²)^l ‖g(w)‖/u ≤ C R⁻¹ exp(-(log R - |Im z|)²/(8σ²))`. -/
theorem kernelWeight_le {σ m κ R u : ℝ} {z : ℂ} (l : ℕ) (hσ : σ ≠ 0) (hκ : 1 ≤ κ) (hR : 0 < R)
    (hu : u ∈ Icc (R / κ) (κ * R)) (hY : 1 ≤ |z.im|) :
    kernelWeight σ m l u z ≤
      weightConst σ m κ l * R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)) := by
  have hκ0 : 0 < κ := by linarith
  have hu0 : 0 < u := (div_pos hR hκ0).trans_le hu.1
  have hs0 : Complex.sin z ≠ 0 := sin_ne_zero_of_one_le hY
  set w := logArg u z with hw
  have hre : w.re = Real.log u - Real.log ‖Complex.sin z‖ := by
    simp [hw, logArg, Complex.log_re]
  have him : |w.im| ≤ π := by
    have : w.im = -(Complex.sin z).arg := by simp [hw, logArg, Complex.log_im]
    rw [this, abs_neg, abs_le]
    exact ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩
  have him2 : w.im ^ 2 ≤ π ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) him 2
  -- `|log u - log R| ≤ log κ`
  have hlogu : |Real.log u - Real.log R| ≤ Real.log κ := by
    rw [abs_le]; constructor
    · have := Real.log_le_log (div_pos hR hκ0) hu.1
      rw [Real.log_div hR.ne' hκ0.ne'] at this; linarith
    · have := Real.log_le_log hu0 hu.2
      rw [Real.log_mul hκ0.ne' hR.ne'] at this; linarith
  have hlogs := abs_log_norm_sin_sub_le hY
  set a := Real.log R - |z.im| with ha
  set e := w.re - m - a with he
  have hE : |e| ≤ Real.log κ + Real.log 4 + |m| := by
    have : e = (Real.log u - Real.log R) - (Real.log ‖Complex.sin z‖ - |z.im|) - m := by
      rw [he, hre, ha]; ring
    rw [this]
    calc abs ((Real.log u - Real.log R) - (Real.log ‖Complex.sin z‖ - |z.im|) - m)
        ≤ |Real.log u - Real.log R| + abs (Real.log ‖Complex.sin z‖ - |z.im|) + |m| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact abs_sub _ _
      _ ≤ _ := by gcongr
  set E := Real.log κ + Real.log 4 + |m| with hEdef
  have hσ2 : 0 < σ ^ 2 := by positivity
  set c := 1 / (2 * σ ^ 2) with hc
  have hc0 : 0 < c := by positivity
  -- polynomial factor: `‖w - m‖² ≤ (Re w - m)² + π²`
  have hnorm : ‖w - m‖ ^ 2 = (w.re - m) ^ 2 + w.im ^ 2 := by
    rw [Complex.sq_norm, normSq_apply]; simp [sq]
  have hpoly : (1 + ‖w - m‖ ^ 2) ^ l ≤ (1 + π ^ 2) ^ l * (1 + (w.re - m) ^ 2) ^ l := by
    rw [← mul_pow]
    refine pow_le_pow_left₀ (by positivity) ?_ l
    rw [hnorm]; nlinarith [sq_nonneg (w.re - m)]
  have hg := norm_gaussC_le σ m w
  have hg' : ‖gaussC σ m w‖ ≤ Real.exp (π ^ 2 / (2 * σ ^ 2)) * Real.exp (-c * (w.re - m) ^ 2) := by
    refine hg.trans ?_
    gcongr
    · exact le_of_eq (by rw [hc]; ring)
  have habs := one_add_sq_pow_mul_exp_le hc0 l (w.re - m)
  -- `exp(-(c/2) (a+e)²) ≤ exp(c E²/2) exp(-(c/4) a²)`
  have hgauss : Real.exp (-(c / 2) * (w.re - m) ^ 2) ≤
      Real.exp (E ^ 2 / (4 * σ ^ 2)) * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hr : w.re - m = a + e := by rw [he]; ring
    have h1 := sq_add_ge a e
    have h2 : e ^ 2 ≤ E ^ 2 := by
      rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg _) hE 2
    rw [hr, hc, ← ha]
    have : 0 < 4 * σ ^ 2 := by positivity
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    field_simp
    nlinarith [h1, h2]
  -- assemble
  unfold kernelWeight
  rw [← hw]
  have hP : 0 ≤ (1 + (w.re - m) ^ 2) ^ l := by positivity
  have hstep : (1 + ‖w - m‖ ^ 2) ^ l * ‖gaussC σ m w‖ ≤
      (1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
        (2 ^ l * (1 + l.factorial * (2 / c) ^ l)) *
        (Real.exp (E ^ 2 / (4 * σ ^ 2)) *
          Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2))) := by
    calc (1 + ‖w - m‖ ^ 2) ^ l * ‖gaussC σ m w‖
        ≤ ((1 + π ^ 2) ^ l * (1 + (w.re - m) ^ 2) ^ l) *
            (Real.exp (π ^ 2 / (2 * σ ^ 2)) * Real.exp (-c * (w.re - m) ^ 2)) :=
          mul_le_mul hpoly hg' (norm_nonneg _) (by positivity)
      _ = (1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
            ((1 + (w.re - m) ^ 2) ^ l * Real.exp (-c * (w.re - m) ^ 2)) := by ring
      _ ≤ (1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
            (2 ^ l * (1 + l.factorial * (2 / c) ^ l) * Real.exp (-(c / 2) * (w.re - m) ^ 2)) := by
          gcongr
      _ ≤ _ := by
          rw [← mul_assoc]
          gcongr
  have hinv : 1 / u ≤ κ * R⁻¹ := by
    rw [div_le_iff₀ hu0]
    have := hu.1
    rw [div_le_iff₀ hκ0] at this
    calc (1 : ℝ) = R⁻¹ * R := by field_simp
      _ ≤ R⁻¹ * (u * κ) := by gcongr
      _ = κ * R⁻¹ * u := by ring
  rw [div_eq_mul_one_div]
  calc (1 + ‖w - m‖ ^ 2) ^ l * ‖gaussC σ m w‖ * (1 / u)
      ≤ ((1 + π ^ 2) ^ l * Real.exp (π ^ 2 / (2 * σ ^ 2)) *
          (2 ^ l * (1 + l.factorial * (2 / c) ^ l)) *
          (Real.exp (E ^ 2 / (4 * σ ^ 2)) *
            Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)))) * (κ * R⁻¹) :=
        mul_le_mul hstep hinv (by positivity) (by positivity)
    _ = weightConst σ m κ l * R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)) := by
        rw [weightConst, hc, hEdef]; ring

/-! ### Assembly of `(kbound)` -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **Rung-3 hypothesis** (derivative bounds of the cut-off kernel `F = cutoffs · K` on
`(A,B) ∈ Fin 4 → ℝ`): `F` is `Cˡ`, vanishes off `[-2,2]^4`, and at every offset `F` and `D^l F`
are dominated by `D` times the weight of `b_z` at some `u ∈ [R/κ, κR]` (Qiu: only
`R/4 < v < 3R` occurs and `h/u` is bounded). -/
structure KernelDerivBound (F : (Fin 4 → ℝ) → E) (l : ℕ) (σ m κ R D : ℝ) (z : ℂ) : Prop where
  contDiff : ContDiff ℝ l F
  support_subset : Function.support F ⊆ torusBox 4
  dom : ∀ x, ∃ u ∈ Icc (R / κ) (κ * R),
    ‖F x‖ ≤ D * kernelWeight σ m l u z ∧ ‖iteratedFDeriv ℝ l F x‖ ≤ D * kernelWeight σ m l u z

/-- **Eq. `(kbound)`**: `‖K_{p,q}‖ ≤ C_l (1+|p|+|q|)^{-l} R^{-1} exp(-c (log R - Y)²)`,
`c = 1/(8σ²)`, for the torus coefficients of period four in `(A,B)`. -/
theorem kbound {F : (Fin 4 → ℝ) → E} {l : ℕ} {σ m κ R D : ℝ} {z : ℂ}
    (hF : KernelDerivBound F l σ m κ R D z) (hσ : σ ≠ 0) (hκ : 1 ≤ κ) (hR : 0 < R)
    (hD : 0 ≤ D) (hY : 1 ≤ |z.im|) (n : Fin 4 → ℤ) :
    ‖torusCoeff F n‖ ≤
      max 1 (2 * ((4 : ℕ) + 1) / π) ^ l * (D * weightConst σ m κ l) / (1 + ∑ i, |(n i : ℝ)|) ^ l *
        (R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2))) := by
  set B := D * (weightConst σ m κ l * R⁻¹ * Real.exp (-(Real.log R - |z.im|) ^ 2 / (8 * σ ^ 2)))
    with hB
  have hdom : ∀ x, ‖F x‖ ≤ B ∧ ‖iteratedFDeriv ℝ l F x‖ ≤ B := by
    intro x
    obtain ⟨u, hu, h0, h1⟩ := hF.dom x
    have hw := kernelWeight_le l hσ hκ hR hu hY (m := m)
    exact ⟨h0.trans (mul_le_mul_of_nonneg_left hw hD), h1.trans (mul_le_mul_of_nonneg_left hw hD)⟩
  have h := norm_torusCoeff_le_poly (k := 4) l hF.contDiff hF.support_subset
    (fun x => (hdom x).1) (fun x => (hdom x).2) n
  rw [max_self] at h
  refine h.trans (le_of_eq ?_)
  rw [hB]
  push_cast
  ring

end StatMech.Ising.Scaling.KernelGaussian
