/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import MathlibExt.Analysis.Scattering.ScatCommutatorBound3D
public import MathlibExt.Analysis.Scattering.ScatteringTensorFrozenKernel3D

/-!
# Kernels of the frozen gauge operator `⟨D⟩⁻³ P(D)` (tensor rigidity rung 4e-op-K)

PARTIAL: work in progress.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3)
open MathlibExt.Analysis.Scattering.KernelL2ToH1Schur3D (decayProf)
open Set MeasureTheory Real Filter FourierTransform
open scoped Topology RealInnerProductSpace Nat
open VectorFourier (fourierSMulRight fourierSMulRight_apply norm_fourierSMulRight)

/-! ## Scalar integrals -/

theorem pow_mul_exp_neg_le (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : x ^ n * exp (-x) ≤ n ! := by
  have h := pow_div_factorial_le_exp x hx n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h
  calc x ^ n * exp (-x) ≤ exp x * n ! * exp (-x) := by gcongr
    _ = n ! := by rw [mul_comm (exp x), mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]

theorem integrableOn_pow_exp (n : ℕ) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun s : ℝ => s ^ n * exp (-(l * s))) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := (n : ℝ)) (p := 1) (b := l)
    (by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith) one_pos hl
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [rpow_natCast, rpow_one, neg_mul]

theorem integral_pow_exp (n : ℕ) {l : ℝ} (hl : 0 < l) :
    ∫ s in Ioi (0 : ℝ), s ^ n * exp (-(l * s)) = n ! / l ^ (n + 1) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (by positivity) hl
  rw [Real.Gamma_nat_eq_factorial] at h
  have hc : (fun t : ℝ => t ^ ((n : ℝ) + 1 - 1) * exp (-(l * t))) =
      fun t : ℝ => t ^ n * exp (-(l * t)) := by
    funext t; rw [add_sub_cancel_right, rpow_natCast]
  rw [hc] at h
  rw [h, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast, one_div_pow]
  ring

/-- `∫₀^∞ (a + b s + c s²) e^{-l s} ds = a / l + b / l² + 2 c / l³`. -/
theorem poly2_exp (a b c : ℝ) {l : ℝ} (hl : 0 < l) :
    IntegrableOn (fun s : ℝ => (a + b * s + c * s ^ 2) * exp (-(l * s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), (a + b * s + c * s ^ 2) * exp (-(l * s)) =
        a / l + b / l ^ 2 + 2 * c / l ^ 3 := by
  have h0 := integrableOn_pow_exp 0 hl
  have h1 := integrableOn_pow_exp 1 hl
  have h2 := integrableOn_pow_exp 2 hl
  have he : (fun s : ℝ => (a + b * s + c * s ^ 2) * exp (-(l * s))) = fun s =>
      a * (s ^ 0 * exp (-(l * s))) + b * (s ^ 1 * exp (-(l * s))) +
        c * (s ^ 2 * exp (-(l * s))) := by funext s; ring
  rw [he]
  have i0 : IntegrableOn (fun s : ℝ => a * (s ^ 0 * exp (-(l * s)))) (Ioi 0) := h0.const_mul a
  have i1 : IntegrableOn (fun s : ℝ => b * (s ^ 1 * exp (-(l * s)))) (Ioi 0) := h1.const_mul b
  have i2 : IntegrableOn (fun s : ℝ => c * (s ^ 2 * exp (-(l * s)))) (Ioi 0) := h2.const_mul c
  have i01 : IntegrableOn (fun s : ℝ => a * (s ^ 0 * exp (-(l * s))) +
      b * (s ^ 1 * exp (-(l * s)))) (Ioi 0) := i0.add i1
  refine ⟨i01.add i2, ?_⟩
  rw [integral_add i01 i2, integral_add i0 i1, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_pow_exp 0 hl, integral_pow_exp 1 hl, integral_pow_exp 2 hl]
  simp only [Nat.factorial, Nat.cast_one, Nat.cast_ofNat, zero_add, Nat.reduceAdd, pow_one,
    Nat.succ_eq_add_one, Nat.cast_mul]
  field_simp

private theorem inv_rpow_aux {q M x : ℝ} (hx : 0 < x) :
    (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • ((x ^ (-1 : ℝ)) ^ (q - 1) * exp (-(M * x ^ (-1 : ℝ)))) =
      x ^ (-(q + 1)) * exp (-(M / x)) := by
  rw [smul_eq_mul, abs_neg, abs_one, one_mul, ← rpow_mul hx.le, ← mul_assoc, ← rpow_add hx,
    rpow_neg_one, div_eq_mul_inv]
  congr 2; ring

/-- `∫₀^∞ s^{-(q+1)} e^{-M/s} ds = M^{-q} Γ(q)`. -/
theorem inv_rpow_exp {q M : ℝ} (hq : 0 < q) (hM : 0 < M) :
    IntegrableOn (fun s : ℝ => s ^ (-(q + 1)) * exp (-(M / s))) (Ioi 0) ∧
      ∫ s in Ioi (0 : ℝ), s ^ (-(q + 1)) * exp (-(M / s)) = (1 / M) ^ q * Real.Gamma q := by
  set g : ℝ → ℝ := fun y => y ^ (q - 1) * exp (-(M * y))
  have hg : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := q - 1) (p := 1) (b := M)
      (by linarith) one_pos hM
    refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
    simp only [g, rpow_one, neg_mul]
  have hcongr : EqOn (fun x : ℝ => (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ)))
      (fun s : ℝ => s ^ (-(q + 1)) * exp (-(M / s))) (Ioi 0) := fun x hx => inv_rpow_aux hx
  refine ⟨((integrableOn_Ioi_comp_rpow_iff g (p := -1) (by norm_num)).2 hg).congr_fun hcongr
    measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_comp_rpow_Ioi g (p := -1) (by norm_num)]
  have := integral_rpow_mul_exp_neg_mul_Ioi hq hM
  simpa [g] using this

/-! ## Gaussian moments and their Fourier transforms -/

/-- The Gaussian `e^{-s|z|²}`. -/
def gauss (s : ℝ) (z : E3) : ℂ := Complex.exp (-(s : ℂ) * (‖z‖ : ℂ) ^ 2)

theorem norm_gauss (s : ℝ) (z : E3) : ‖gauss s z‖ = exp (-(s * ‖z‖ ^ 2)) := by
  rw [gauss, Complex.norm_exp]
  congr 1
  rw [show (‖z‖ : ℂ) ^ 2 = ((‖z‖ ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_neg,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

theorem continuous_gauss (s : ℝ) : Continuous (gauss s) :=
  Complex.continuous_exp.comp (continuous_const.mul ((Complex.continuous_ofReal.comp
    continuous_norm).pow 2))

theorem integrable_gauss {s : ℝ} (hs : 0 < s) : Integrable (gauss s) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := E3) (b := (s : ℂ))
    (by simpa using hs) 0 0
  convert h using 2 with v
  simp [gauss]

theorem one_add_sq_mul_exp_le {s : ℝ} (hs : 0 < s) (r : ℝ) :
    (1 + r ^ 2) * exp (-(s * r ^ 2)) ≤ (1 + 2 / s) * exp (-((s / 2) * r ^ 2)) := by
  have hx := pow_mul_exp_neg_le 1 (x := s / 2 * r ^ 2) (by positivity)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hx
  have he : exp (-(s * r ^ 2)) = exp (-((s / 2) * r ^ 2)) * exp (-((s / 2) * r ^ 2)) := by
    rw [← exp_add]; ring_nf
  have h1 : exp (-((s / 2) * r ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
  have h2 : r ^ 2 * exp (-((s / 2) * r ^ 2)) ≤ 2 / s := by
    rw [le_div_iff₀ hs]; nlinarith [hx]
  have hp : 0 ≤ exp (-((s / 2) * r ^ 2)) := (exp_pos _).le
  rw [he]
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hp]

/-- A continuous function of quadratic growth times a Gaussian is integrable. -/
theorem integrable_mul_gauss {s : ℝ} (hs : 0 < s) {f : E3 → ℂ} (hf : Continuous f) {C : ℝ}
    (hb : ∀ z, ‖f z‖ ≤ C * (1 + ‖z‖ ^ 2)) : Integrable (fun z => f z * gauss s z) := by
  have hC : 0 ≤ C := by
    have := (norm_nonneg _).trans (hb 0); simp at this; linarith
  refine ((integrable_gauss (half_pos hs)).norm.const_mul (C * (1 + 2 / s))).mono'
    (hf.mul (continuous_gauss s)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_mul, norm_gauss, norm_gauss, mul_assoc]
  calc ‖f z‖ * exp (-(s * ‖z‖ ^ 2)) ≤ C * (1 + ‖z‖ ^ 2) * exp (-(s * ‖z‖ ^ 2)) := by
        gcongr; exact hb z
    _ ≤ C * ((1 + 2 / s) * exp (-((s / 2) * ‖z‖ ^ 2))) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (one_add_sq_mul_exp_le hs _) hC

theorem norm_le_one_add_sq (z : E3) : ‖z‖ ≤ 1 + ‖z‖ ^ 2 := by nlinarith [sq_nonneg (‖z‖ - 1)]

/-- The derivative of `v ↦ e^{-b|v|²}`. -/
theorem hasFDerivAt_cexp_sq_norm (b : ℂ) (x : E3) :
    HasFDerivAt (fun v : E3 => Complex.exp (-b * (‖v‖ : ℂ) ^ 2))
      (Complex.exp (-b * (‖x‖ : ℂ) ^ 2) •
        ((-b * 2) • (Complex.ofRealCLM.comp (innerSL ℝ x)))) x := by
  have h1 : HasFDerivAt (fun v : E3 => ‖v‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa using (hasFDerivAt_id x).norm_sq
  have h2 : HasFDerivAt (fun v : E3 => ((‖v‖ ^ 2 : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (2 • innerSL ℝ x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x h1
  have h3 := (h2.const_mul (-b)).cexp
  convert h3 using 1
  · funext v; push_cast; ring_nf
  · ext v; simp; ring

/-- **Moment rule**: if `𝓕 f = Φ` and `Φ` has derivative `Φ'` at `x`, then
`𝓕 (⟨·, w⟩ f)(x) = (i / 2π) Φ'(x) w`. -/
theorem fourier_inner_mul {f Φ : E3 → ℂ} {Φ' : E3 →L[ℝ] ℂ} {x : E3} (w : E3)
    (hf : Integrable f) (hvf : Integrable fun v : E3 => ‖v‖ * ‖f v‖) (hΦ : 𝓕 f = Φ)
    (hd : HasFDerivAt Φ Φ' x) :
    𝓕 (fun v : E3 => ((⟪v, w⟫ : ℝ) : ℂ) * f v) x = Complex.I / (2 * π) * Φ' w := by
  have h1 := hasFDerivAt_fourier hf hvf x
  rw [hΦ] at h1
  have hu := h1.unique hd
  have hint : Integrable (fourierSMulRight (innerSL ℝ) f) := by
    refine (hvf.const_mul (2 * π)).mono' hf.1.fourierSMulRight (Eventually.of_forall fun v => ?_)
    rw [norm_fourierSMulRight, innerSL_apply_norm, mul_assoc]
  have h2 := fourier_continuousLinearMap_apply (a := w) (v := x) hint
  rw [hu] at h2
  have h3 : 𝓕 (fun v => fourierSMulRight (innerSL ℝ) f v w) x =
      (-(2 * π * Complex.I)) * 𝓕 (fun v : E3 => ((⟪v, w⟫ : ℝ) : ℂ) * f v) x := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    congr 1; funext v
    simp only [fourierSMulRight_apply, smul_eq_mul, Complex.real_smul]
    rw [innerSL_apply_apply]
    ring
  rw [h2, h3]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The constant `(π / s)^{3/2}` of the Gaussian's Fourier transform, as Mathlib writes it. -/
def gc (s : ℝ) : ℂ := ((π : ℂ) / (s : ℂ)) ^ ((Module.finrank ℝ E3 : ℂ) / 2)

/-- The Gaussian's Fourier transform `𝓕 e^{-s|·|²} (x) = (π/s)^{3/2} e^{-(π²/s)|x|²}`. -/
def gaussHat (s : ℝ) (x : E3) : ℂ :=
  gc s * Complex.exp (-((π : ℂ) ^ 2 / (s : ℂ)) * (‖x‖ : ℂ) ^ 2)

theorem fourier_gauss {s : ℝ} (hs : 0 < s) : 𝓕 (gauss s) = gaussHat s := by
  funext x
  have h := fourier_gaussian_innerProductSpace (V := E3) (b := (s : ℂ)) (by simpa using hs) x
  rw [show gauss s = fun v : E3 => Complex.exp (-(s : ℂ) * (‖v‖ : ℂ) ^ 2) from rfl, h, gaussHat,
    gc]
  congr 2; ring

theorem hasFDerivAt_gaussHat (s : ℝ) (x : E3) :
    HasFDerivAt (gaussHat s) (gc s • (Complex.exp (-((π : ℂ) ^ 2 / (s : ℂ)) * (‖x‖ : ℂ) ^ 2) •
        ((-((π : ℂ) ^ 2 / (s : ℂ)) * 2) • (Complex.ofRealCLM.comp (innerSL ℝ x))))) x := by
  have h := (hasFDerivAt_cexp_sq_norm ((π : ℂ) ^ 2 / (s : ℂ)) x).const_mul (gc s)
  convert h using 1
  funext v; simp only [gaussHat, neg_mul]

theorem abs_coord_le (v : E3) (k : Fin 3) : |v k| ≤ ‖v‖ := by
  have := PiLp.norm_apply_le v k
  simpa [Real.norm_eq_abs] using this

theorem inner_single_one (v : E3) (k : Fin 3) : ⟪v, EuclideanSpace.single k (1 : ℝ)⟫ = v k := by
  simp [EuclideanSpace.inner_single_right]

theorem integrable_norm_gauss {s : ℝ} (hs : 0 < s) :
    Integrable fun v : E3 => ‖v‖ * ‖gauss s v‖ := by
  have h := integrable_mul_gauss hs (f := fun v : E3 => ((‖v‖ : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp continuous_norm) (C := 1) (fun z => by
      simpa [Complex.norm_real] using norm_le_one_add_sq z)
  refine h.norm.congr (Eventually.of_forall fun v => ?_)
  simp [norm_mul, Complex.norm_real]

theorem integrable_coord_gauss {s : ℝ} (hs : 0 < s) (k : Fin 3) :
    Integrable fun v : E3 => ((v k : ℝ) : ℂ) * gauss s v :=
  integrable_mul_gauss hs (Complex.continuous_ofReal.comp (EuclideanSpace.proj k).continuous)
    (C := 1) (fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact (abs_coord_le z k).trans (norm_le_one_add_sq z))

theorem integrable_norm_coord_gauss {s : ℝ} (hs : 0 < s) (k : Fin 3) :
    Integrable fun v : E3 => ‖v‖ * ‖((v k : ℝ) : ℂ) * gauss s v‖ := by
  have h := integrable_mul_gauss hs (f := fun v : E3 => ((‖v‖ * v k : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp (continuous_norm.mul (EuclideanSpace.proj k).continuous))
    (C := 1) (fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul, abs_mul, abs_norm]
      have h1 := abs_coord_le z k
      nlinarith [norm_nonneg z, abs_nonneg (z k)])
  refine h.norm.congr (Eventually.of_forall fun v => ?_)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_norm]
  ring

theorem integrable_coord2_gauss {s : ℝ} (hs : 0 < s) (k l : Fin 3) :
    Integrable fun v : E3 => ((v l : ℝ) : ℂ) * (((v k : ℝ) : ℂ) * gauss s v) := by
  have h := integrable_mul_gauss hs (f := fun v : E3 => ((v l * v k : ℝ) : ℂ))
    (Complex.continuous_ofReal.comp ((EuclideanSpace.proj l).continuous.mul
      (EuclideanSpace.proj k).continuous))
    (C := 1) (fun z => by
      rw [Complex.norm_real, Real.norm_eq_abs, one_mul, abs_mul]
      have h1 := abs_coord_le z k
      have h2 := abs_coord_le z l
      nlinarith [norm_nonneg z, abs_nonneg (z k), abs_nonneg (z l)])
  refine h.congr (Eventually.of_forall fun v => ?_)
  push_cast; ring

theorem proj_single_one (k l : Fin 3) :
    (EuclideanSpace.proj k : E3 →L[ℝ] ℝ) (EuclideanSpace.single l (1 : ℝ)) =
      if k = l then 1 else 0 := by
  simp

theorem hasFDerivAt_coord_c (k : Fin 3) (x : E3) :
    HasFDerivAt (fun v : E3 => ((v k : ℝ) : ℂ))
      (Complex.ofRealCLM.comp (EuclideanSpace.proj k : E3 →L[ℝ] ℝ)) x :=
  Complex.ofRealCLM.hasFDerivAt.comp x (EuclideanSpace.proj k : E3 →L[ℝ] ℝ).hasFDerivAt

/-- First moment: `𝓕 (z_k e^{-s|z|²}) = -(π i / s) x_k 𝓕(e^{-s|z|²})`. -/
theorem fourier_coord_gauss {s : ℝ} (hs : 0 < s) (k : Fin 3) (x : E3) :
    𝓕 (fun v : E3 => ((v k : ℝ) : ℂ) * gauss s v) x =
      -((π : ℂ) * Complex.I / (s : ℂ)) * ((x k : ℝ) : ℂ) * gaussHat s x := by
  have hk : (fun v : E3 => ((v k : ℝ) : ℂ) * gauss s v) =
      fun v => ((⟪v, EuclideanSpace.single k (1 : ℝ)⟫ : ℝ) : ℂ) * gauss s v := by
    funext v; rw [inner_single_one]
  rw [hk, fourier_inner_mul _ (integrable_gauss hs) (integrable_norm_gauss hs) (fourier_gauss hs)
    (hasFDerivAt_gaussHat s x)]
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_single_one, Complex.ofRealCLM_apply, smul_eq_mul, gaussHat]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  field_simp

/-- Second moment: `𝓕 (z_l z_k e^{-s|z|²}) = (δ_{kl} / 2s - (π²/s²) x_k x_l) 𝓕(e^{-s|z|²})`. -/
theorem fourier_coord2_gauss {s : ℝ} (hs : 0 < s) (k l : Fin 3) (x : E3) :
    𝓕 (fun v : E3 => ((v l : ℝ) : ℂ) * (((v k : ℝ) : ℂ) * gauss s v)) x =
      ((if k = l then 1 else 0) / (2 * (s : ℂ)) -
        (π : ℂ) ^ 2 / (s : ℂ) ^ 2 * ((x k : ℝ) : ℂ) * ((x l : ℝ) : ℂ)) * gaussHat s x := by
  set c : ℂ := -((π : ℂ) * Complex.I / (s : ℂ))
  have hΦ : 𝓕 (fun v : E3 => ((v k : ℝ) : ℂ) * gauss s v) =
      fun x => c * ((x k : ℝ) : ℂ) * gaussHat s x := funext (fourier_coord_gauss hs k)
  have hd := (((hasFDerivAt_coord_c k x).const_mul c).mul (hasFDerivAt_gaussHat s x))
  have hl : (fun v : E3 => ((v l : ℝ) : ℂ) * (((v k : ℝ) : ℂ) * gauss s v)) =
      fun v => ((⟪v, EuclideanSpace.single l (1 : ℝ)⟫ : ℝ) : ℂ) *
        (((v k : ℝ) : ℂ) * gauss s v) := by
    funext v; rw [inner_single_one]
  rw [hl, fourier_inner_mul _ (integrable_coord_gauss hs k) (integrable_norm_coord_gauss hs k)
    hΦ hd]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, inner_single_one,
    Complex.ofRealCLM_apply, smul_eq_mul, gaussHat, proj_single_one, c]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  split_ifs with h
  · subst h
    field_simp
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring
  · field_simp
    ring_nf
    rw [Complex.I_sq]
    push_cast
    ring

/-! ## Quadratic symbols and the subordinated kernel -/

/-- A quadratic polynomial `P(ν) = α + Σ β_k ν_k + Σ γ_{kl} ν_k ν_l` with complex coefficients. -/
structure QP where
  α : ℂ
  β : Fin 3 → ℂ
  γ : Fin 3 → Fin 3 → ℂ

namespace QP

variable (P : QP)

def eval (ν : E3) : ℂ :=
  P.α + ∑ k, P.β k * ((ν k : ℝ) : ℂ) + ∑ k, ∑ l, P.γ k l * ((ν k : ℝ) : ℂ) * ((ν l : ℝ) : ℂ)

def tr : ℂ := ∑ k, P.γ k k

/-- The coefficient size `|α| + Σ|β_k| + Σ|γ_{kl}|`. -/
def size : ℝ := ‖P.α‖ + ∑ k, ‖P.β k‖ + ∑ k, ∑ l, ‖P.γ k l‖

/-- The `s`-dependent amplitude `α/s + (i/π) Σ β_k z_k + tr γ / 2π² - (s/π²) Σ γ_{kl} z_k z_l`. -/
def amp (s : ℝ) (z : E3) : ℂ :=
  P.α / (s : ℂ) + Complex.I / (π : ℂ) * ∑ k, P.β k * ((z k : ℝ) : ℂ) +
    P.tr / (2 * (π : ℂ) ^ 2) -
    (s : ℂ) / (π : ℂ) ^ 2 * ∑ k, ∑ l, P.γ k l * ((z k : ℝ) : ℂ) * ((z l : ℝ) : ℂ)

end QP

/-- The subordination integrand `e^{-F²/4s} amp_P(s, z) e^{-s|z|²} / 4π²`. -/
def gk (F : ℝ) (P : QP) (s : ℝ) (z : E3) : ℂ :=
  ((exp (-(F ^ 2 / (4 * s))) / (4 * π ^ 2) : ℝ) : ℂ) * (P.amp s z * gauss s z)

theorem integrable_fourier_integrand {f : E3 → ℂ} (hf : Integrable f) (ν : E3) :
    Integrable fun v : E3 => Complex.exp (((-2 * π * ⟪v, ν⟫ : ℝ) : ℂ) * Complex.I) * f v := by
  refine hf.norm.mono' (Continuous.aestronglyMeasurable (Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner
      continuous_const))).mul continuous_const)) |>.mul hf.1) (Eventually.of_forall fun v => ?_)
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Linearity of `𝓕` on a combination `a₀ f₀ + Σ b_k f₁ₖ + Σ c_{kl} f₂ₖₗ`. -/
theorem fourier_lin3 (a₀ : ℂ) (b : Fin 3 → ℂ) (c : Fin 3 → Fin 3 → ℂ) {f₀ : E3 → ℂ}
    {f₁ : Fin 3 → E3 → ℂ} {f₂ : Fin 3 → Fin 3 → E3 → ℂ} (h₀ : Integrable f₀)
    (h₁ : ∀ k, Integrable (f₁ k)) (h₂ : ∀ k l, Integrable (f₂ k l)) (ν : E3) :
    𝓕 (fun z => a₀ * f₀ z + ∑ k, b k * f₁ k z + ∑ k, ∑ l, c k l * f₂ k l z) ν =
      a₀ * 𝓕 f₀ ν + ∑ k, b k * 𝓕 (f₁ k) ν + ∑ k, ∑ l, c k l * 𝓕 (f₂ k l) ν := by
  simp only [Real.fourier_eq', smul_eq_mul]
  set e : E3 → ℂ := fun v => Complex.exp (((-2 * π * ⟪v, ν⟫ : ℝ) : ℂ) * Complex.I)
  have i₀ := integrable_fourier_integrand h₀ ν
  have i₁ := fun k => integrable_fourier_integrand (h₁ k) ν
  have i₂ := fun k l => integrable_fourier_integrand (h₂ k l) ν
  have he : (fun v => e v * (a₀ * f₀ v + ∑ k, b k * f₁ k v + ∑ k, ∑ l, c k l * f₂ k l v)) =
      fun v => a₀ * (e v * f₀ v) + ∑ k, b k * (e v * f₁ k v) +
        ∑ k, ∑ l, c k l * (e v * f₂ k l v) := by
    funext v; simp only [mul_add, Finset.mul_sum]; congr 1; congr 1
    · ring
    · exact Finset.sum_congr rfl fun k _ => by ring
    · exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have j₁ : Integrable fun v => ∑ k, b k * (e v * f₁ k v) :=
    integrable_finsetSum _ fun k _ => (i₁ k).const_mul (b k)
  have j₂ : Integrable fun v => ∑ k, ∑ l, c k l * (e v * f₂ k l v) :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (i₂ k l).const_mul _
  have j₀ : Integrable fun v => a₀ * (e v * f₀ v) := i₀.const_mul a₀
  have j01 : Integrable fun v => a₀ * (e v * f₀ v) + ∑ k, b k * (e v * f₁ k v) := j₀.add j₁
  rw [he, integral_add j01 j₂, integral_add j₀ j₁, integral_const_mul,
    integral_finsetSum _ fun k _ => (i₁ k).const_mul (b k),
    integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (i₂ k l).const_mul _]
  congr 1; congr 1
  · exact Finset.sum_congr rfl fun k _ => integral_const_mul _ _
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun l _ => (i₂ k l).const_mul _]
    exact Finset.sum_congr rfl fun l _ => integral_const_mul _ _

/-- The Fourier transform of the integrand at fixed `s > 0`:
`𝓕 (amp_P(s, ·) e^{-s|·|²}) (ν) = (P(ν)/s) 𝓕(e^{-s|·|²})(ν)`. -/
theorem fourier_amp_gauss (P : QP) {s : ℝ} (hs : 0 < s) (ν : E3) :
    𝓕 (fun z => P.amp s z * gauss s z) ν = P.eval ν / (s : ℂ) * gaussHat s ν := by
  have hf : (fun z => P.amp s z * gauss s z) = fun z =>
      (P.α / (s : ℂ) + P.tr / (2 * (π : ℂ) ^ 2)) * gauss s z +
        ∑ k, (Complex.I / (π : ℂ) * P.β k) * (((z k : ℝ) : ℂ) * gauss s z) +
        ∑ k, ∑ l, (-((s : ℂ) / (π : ℂ) ^ 2) * P.γ k l) *
          (((z l : ℝ) : ℂ) * (((z k : ℝ) : ℂ) * gauss s z)) := by
    funext z
    simp only [QP.amp, Fin.sum_univ_three]
    ring
  rw [hf, fourier_lin3 _ _ _ (integrable_gauss hs) (fun k => integrable_coord_gauss hs k)
    (fun k l => integrable_coord2_gauss hs k l), fourier_gauss hs]
  simp only [fourier_coord_gauss hs, fourier_coord2_gauss hs, QP.eval, QP.tr, Fin.sum_univ_three,
    Fin.isValue]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_pos.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  simp only [show ((0 : Fin 3) = 1) = False by decide, show ((0 : Fin 3) = 2) = False by decide,
    show ((1 : Fin 3) = 0) = False by decide, show ((1 : Fin 3) = 2) = False by decide,
    show ((2 : Fin 3) = 0) = False by decide, show ((2 : Fin 3) = 1) = False by decide,
    ite_true, ite_false]
  field_simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-! ## Bounds on the integrand -/

namespace QP

variable (P : QP)

def bn : ℝ := ∑ k, ‖P.β k‖
def cn : ℝ := ∑ k, ∑ l, ‖P.γ k l‖

theorem bn_nonneg : 0 ≤ P.bn := Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem cn_nonneg : 0 ≤ P.cn :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem size_eq : P.size = ‖P.α‖ + P.bn + P.cn := rfl
theorem size_nonneg : 0 ≤ P.size := by
  rw [size_eq]; have := P.bn_nonneg; have := P.cn_nonneg; positivity

theorem norm_tr_le : ‖P.tr‖ ≤ P.cn :=
  (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
    Finset.single_le_sum (f := fun l => ‖P.γ k l‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ k))

theorem norm_lin_le (z : E3) : ‖∑ k, P.β k * ((z k : ℝ) : ℂ)‖ ≤ P.bn * ‖z‖ := by
  refine (norm_sum_le _ _).trans ?_
  rw [bn, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_coord_le z k) (norm_nonneg _)

theorem norm_quad_le (z : E3) :
    ‖∑ k, ∑ l, P.γ k l * ((z k : ℝ) : ℂ) * ((z l : ℝ) : ℂ)‖ ≤ P.cn * ‖z‖ ^ 2 := by
  refine (norm_sum_le _ _).trans ?_
  rw [cn, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_assoc, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul (abs_coord_le z k) (abs_coord_le z l)
    (abs_nonneg _) (norm_nonneg _)) (norm_nonneg _)

theorem norm_amp_le {s : ℝ} (hs : 0 < s) (z : E3) :
    ‖P.amp s z‖ ≤ P.size * (1 / s + 1 + ‖z‖ + s * ‖z‖ ^ 2) := by
  have hpi1 : 1 ≤ π := by linarith [pi_gt_three]
  have hpi : (0 : ℝ) < π := pi_pos
  have h1 : ‖P.α / (s : ℂ)‖ = ‖P.α‖ / s := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
  have h2 : ‖Complex.I / (π : ℂ) * ∑ k, P.β k * ((z k : ℝ) : ℂ)‖ ≤ P.bn * ‖z‖ := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi]
    calc 1 / π * ‖∑ k, P.β k * ((z k : ℝ) : ℂ)‖ ≤ 1 * (P.bn * ‖z‖) := by
          gcongr
          · rw [div_le_one hpi]; exact hpi1
          · exact P.norm_lin_le z
      _ = P.bn * ‖z‖ := one_mul _
  have h3 : ‖P.tr / (2 * (π : ℂ) ^ 2)‖ ≤ P.cn := by
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpi,
      Complex.norm_two]
    rw [div_le_iff₀ (by positivity)]
    exact P.norm_tr_le.trans (le_mul_of_one_le_right P.cn_nonneg (by nlinarith))
  have h4 : ‖(s : ℂ) / (π : ℂ) ^ 2 * ∑ k, ∑ l, P.γ k l * ((z k : ℝ) : ℂ) * ((z l : ℝ) : ℂ)‖ ≤
      s * (P.cn * ‖z‖ ^ 2) := by
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_pos hpi, abs_of_pos hs]
    exact mul_le_mul (div_le_self hs.le (by nlinarith)) (P.norm_quad_le z) (norm_nonneg _)
      hs.le
  have hamp := (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le (P.α / (s : ℂ)) _).trans (add_le_add le_rfl h2)) h3)) h4)
  unfold amp
  refine hamp.trans ?_
  rw [h1, size_eq]
  have := P.bn_nonneg; have := P.cn_nonneg; have hα := norm_nonneg P.α
  have hz := norm_nonneg z
  have hsi : 0 < 1 / s := by positivity
  rw [div_eq_mul_one_div ‖P.α‖ s]
  nlinarith [mul_nonneg hα hz, mul_nonneg P.bn_nonneg hsi.le, mul_nonneg P.cn_nonneg hsi.le,
    mul_nonneg hα (sq_nonneg ‖z‖), mul_nonneg P.bn_nonneg (sq_nonneg ‖z‖), hs.le,
    mul_nonneg (mul_nonneg hα hs.le) (sq_nonneg ‖z‖),
    mul_nonneg (mul_nonneg P.bn_nonneg hs.le) (sq_nonneg ‖z‖), mul_nonneg P.cn_nonneg hz,
    mul_nonneg hα hsi.le, mul_nonneg P.bn_nonneg hz]

end QP

theorem continuous_amp (P : QP) (s : ℝ) : Continuous (P.amp s) := by
  unfold QP.amp
  have hc : ∀ k : Fin 3, Continuous fun z : E3 => ((z k : ℝ) : ℂ) := fun k =>
    Complex.continuous_ofReal.comp (EuclideanSpace.proj k).continuous
  refine ((continuous_const.add (continuous_const.mul (continuous_finsetSum _ fun k _ =>
    continuous_const.mul (hc k)))).add continuous_const).sub (continuous_const.mul
      (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        (continuous_const.mul (hc k)).mul (hc l)))

theorem poly_gauss_le {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 0 ≤ r) :
    (1 / s + 1 + r + s * r ^ 2) * exp (-(s * r ^ 2)) ≤ (2 / s + 5) * exp (-((s / 2) * r ^ 2)) := by
  have hx := pow_mul_exp_neg_le 1 (x := s / 2 * r ^ 2) (by positivity)
  simp only [pow_one, Nat.factorial_one, Nat.cast_one] at hx
  have he : exp (-(s * r ^ 2)) = exp (-((s / 2) * r ^ 2)) * exp (-((s / 2) * r ^ 2)) := by
    rw [← exp_add]; ring_nf
  have h1 : exp (-((s / 2) * r ^ 2)) ≤ 1 := exp_le_one_iff.2 (by nlinarith [sq_nonneg r])
  have hp : 0 < exp (-((s / 2) * r ^ 2)) := exp_pos _
  have hr2 : r ≤ 1 / s + s * r ^ 2 := by
    rw [div_add' _ _ _ hs.ne', le_div_iff₀ hs]; nlinarith [sq_nonneg (s * r - 1)]
  have hsi : 0 < 1 / s := by positivity
  rw [he]
  have hsr : s * r ^ 2 * exp (-((s / 2) * r ^ 2)) ≤ 2 := by nlinarith
  have hq : 0 ≤ s * r ^ 2 := by positivity
  calc (1 / s + 1 + r + s * r ^ 2) * (exp (-((s / 2) * r ^ 2)) * exp (-((s / 2) * r ^ 2)))
      ≤ (2 / s + 1 + 2 * (s * r ^ 2)) * (exp (-((s / 2) * r ^ 2)) *
          exp (-((s / 2) * r ^ 2))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [show 2 / s = 1 / s + 1 / s by ring]; linarith
    _ = (2 / s + 1) * exp (-((s / 2) * r ^ 2)) * exp (-((s / 2) * r ^ 2)) +
          2 * (s * r ^ 2 * exp (-((s / 2) * r ^ 2))) * exp (-((s / 2) * r ^ 2)) := by ring
    _ ≤ (2 / s + 1) * exp (-((s / 2) * r ^ 2)) * 1 + 2 * 2 * exp (-((s / 2) * r ^ 2)) := by
        gcongr
    _ = (2 / s + 5) * exp (-((s / 2) * r ^ 2)) := by ring

theorem norm_gk_eq (F : ℝ) (P : QP) (s : ℝ) (z : E3) :
    ‖gk F P s z‖ = exp (-(F ^ 2 / (4 * s))) / (4 * π ^ 2) * ‖P.amp s z‖ *
      exp (-(s * ‖z‖ ^ 2)) := by
  rw [gk, norm_mul, norm_mul, norm_gauss, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), mul_assoc]

theorem norm_gk_le (F : ℝ) (P : QP) {s : ℝ} (hs : 0 < s) (z : E3) :
    ‖gk F P s z‖ ≤ P.size / (4 * π ^ 2) * exp (-(F ^ 2 / (4 * s))) *
      ((2 / s + 5) * exp (-((s / 2) * ‖z‖ ^ 2))) := by
  rw [norm_gk_eq]
  have hc : 0 ≤ exp (-(F ^ 2 / (4 * s))) / (4 * π ^ 2) := by positivity
  calc exp (-(F ^ 2 / (4 * s))) / (4 * π ^ 2) * ‖P.amp s z‖ * exp (-(s * ‖z‖ ^ 2))
      ≤ exp (-(F ^ 2 / (4 * s))) / (4 * π ^ 2) *
          (P.size * (1 / s + 1 + ‖z‖ + s * ‖z‖ ^ 2)) * exp (-(s * ‖z‖ ^ 2)) := by
        gcongr; exact P.norm_amp_le hs z
    _ = exp (-(F ^ 2 / (4 * s))) / (4 * π ^ 2) * P.size *
          ((1 / s + 1 + ‖z‖ + s * ‖z‖ ^ 2) * exp (-(s * ‖z‖ ^ 2))) := by ring
    _ ≤ exp (-(F ^ 2 / (4 * s))) / (4 * π ^ 2) * P.size *
          ((2 / s + 5) * exp (-((s / 2) * ‖z‖ ^ 2))) := by
        exact mul_le_mul_of_nonneg_left (poly_gauss_le hs (norm_nonneg z))
          (mul_nonneg hc P.size_nonneg)
    _ = _ := by ring

theorem integrable_gk (F : ℝ) (P : QP) {s : ℝ} (hs : 0 < s) : Integrable (gk F P s) := by
  have h := integrable_mul_gauss hs (continuous_amp P s) (C := P.size * (1 / s + 2 + s))
    (fun z => by
      refine (P.norm_amp_le hs z).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ P.size_nonneg
      have := norm_le_one_add_sq z
      have hsi : 0 < 1 / s := by positivity
      nlinarith [sq_nonneg ‖z‖, mul_nonneg hsi.le (sq_nonneg ‖z‖), mul_nonneg hs.le (sq_nonneg ‖z‖)])
  exact h.const_mul _

theorem continuousOn_gk (F : ℝ) (P : QP) :
    ContinuousOn (fun p : ℝ × E3 => gk F P p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro p hp
  have h : 0 < p.1 := hp.1
  apply ContinuousAt.continuousWithinAt
  unfold gk QP.amp gauss
  fun_prop (disch := first | positivity | exact Complex.ofReal_ne_zero.2 h.ne' | exact h.ne')

/-! ## Fubini: integrability on `(0, ∞) × ℝ³` -/

/-- The subordinated kernel `K_P(z) = ∫₀^∞ gk(s, z) ds`, set to `0` on the diagonal. -/
def gaugeKer (F : ℝ) (P : QP) (z : E3) : ℂ :=
  if z = 0 then 0 else ∫ s in Ioi (0 : ℝ), gk F P s z

theorem finrank_E3 : Module.finrank ℝ E3 = 3 := finrank_euclideanSpace_fin

theorem integral_gauss_real {s : ℝ} (hs : 0 < s) :
    ∫ z : E3, exp (-((s / 2) * ‖z‖ ^ 2)) = (2 * π) ^ ((3 : ℝ) / 2) * s ^ (-((1 / 2 : ℝ) + 1)) := by
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E3) (half_pos hs)
  simp only [neg_mul] at h
  rw [h, finrank_E3, show π / (s / 2) = (2 * π) * s⁻¹ by field_simp,
    mul_rpow (by positivity) (by positivity), ← rpow_neg_one, ← rpow_mul hs.le]
  norm_num

theorem integrable_gauss_real {s : ℝ} (hs : 0 < s) :
    Integrable fun z : E3 => exp (-((s / 2) * ‖z‖ ^ 2)) :=
  (integrable_gauss (half_pos hs)).norm.congr (Eventually.of_forall fun z => norm_gauss _ z)

/-- The `s`-weight that dominates `∫ |gk(s, ·)|`. -/
def gkBound (F : ℝ) (P : QP) (s : ℝ) : ℝ :=
  P.size / (4 * π ^ 2) * (2 * π) ^ ((3 : ℝ) / 2) *
    (2 * (s ^ (-((3 / 2 : ℝ) + 1)) * exp (-((F ^ 2 / 4) / s))) +
      5 * (s ^ (-((1 / 2 : ℝ) + 1)) * exp (-((F ^ 2 / 4) / s))))

theorem integrableOn_gkBound {F : ℝ} (hF : 0 < F) (P : QP) :
    IntegrableOn (gkBound F P) (Ioi 0) := by
  have hM : 0 < F ^ 2 / 4 := by positivity
  exact (((inv_rpow_exp (by norm_num) hM).1.const_mul 2).add
    ((inv_rpow_exp (by norm_num) hM).1.const_mul 5)).const_mul _

theorem integral_norm_gk_le (F : ℝ) (P : QP) {s : ℝ} (hs : 0 < s) :
    ∫ z, ‖gk F P s z‖ ≤ gkBound F P s := by
  have hb : Integrable fun z : E3 => P.size / (4 * π ^ 2) * exp (-(F ^ 2 / (4 * s))) *
      ((2 / s + 5) * exp (-((s / 2) * ‖z‖ ^ 2))) :=
    ((integrable_gauss_real hs).const_mul _).const_mul _
  refine (integral_mono (integrable_gk F P hs).norm hb (norm_gk_le F P hs)).trans (le_of_eq ?_)
  rw [integral_const_mul, integral_const_mul, integral_gauss_real hs, gkBound]
  have h1 : s ^ (-((3 / 2 : ℝ) + 1)) = s⁻¹ * s ^ (-((1 / 2 : ℝ) + 1)) := by
    rw [← rpow_neg_one, ← rpow_add hs]; norm_num
  rw [h1, show F ^ 2 / (4 * s) = F ^ 2 / 4 / s by ring]
  field_simp

theorem aesm_gk (F : ℝ) (P : QP) :
    AEStronglyMeasurable (fun p : ℝ × E3 => gk F P p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod volume) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (continuousOn_gk F P).aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)

theorem integrable_gk_prod {F : ℝ} (hF : 0 < F) (P : QP) :
    Integrable (fun p : ℝ × E3 => gk F P p.1 p.2)
      (((volume : Measure ℝ).restrict (Ioi 0)).prod volume) := by
  rw [integrable_prod_iff (aesm_gk F P)]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact integrable_gk F P hs
  · refine (integrableOn_gkBound hF P).mono' (aesm_gk F P).norm.integral_prod_right' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact integral_norm_gk_le F P hs

/-! ## The Fourier identity `𝓕 K_P = P(ν) (F² + 4π²|ν|²)^{-3/2}` -/

theorem integrable_gaugeKer {F : ℝ} (hF : 0 < F) (P : QP) : Integrable (gaugeKer F P) := by
  set μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  have hint := integrable_gk_prod hF P
  have hswap : Integrable (fun z : E3 => ∫ s, ‖gk F P s z‖ ∂μt) :=
    hint.norm.integral_prod_right
  have hmeas : AEStronglyMeasurable (fun z : E3 => ∫ s, gk F P s z ∂μt) volume :=
    (aesm_gk F P).prod_swap.integral_prod_right'
  have hae_ne : ∀ᵐ z : E3 ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have hK : AEStronglyMeasurable (gaugeKer F P) volume := by
    refine hmeas.congr ?_
    filter_upwards [hae_ne] with z hz
    simp [gaugeKer, hz, μt]
  refine hswap.mono' hK (Eventually.of_forall fun z => ?_)
  by_cases hz : z = 0
  · simp only [gaugeKer, hz, if_true, norm_zero]
    exact integral_nonneg fun _ => norm_nonneg _
  · simp only [gaugeKer, hz, if_false]
    exact norm_integral_le_integral_norm _

theorem gamma_three_halves : Real.Gamma (3 / 2) = √π / 2 := by
  rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  ring

theorem const_identity {X : ℝ} (hX : 0 < X) :
    1 / (4 * π ^ 2) * π ^ ((3 : ℝ) / 2) * ((1 / (X / 4)) ^ ((3 : ℝ) / 2) * Real.Gamma (3 / 2)) =
      X ^ (-((3 : ℝ) / 2)) := by
  rw [gamma_three_halves, show 1 / (X / 4) = 4 * X⁻¹ by field_simp,
    mul_rpow (by norm_num) (by positivity), inv_rpow hX.le, ← rpow_neg hX.le]
  have h4 : (4 : ℝ) ^ ((3 : ℝ) / 2) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul (by norm_num)]; norm_num
  have hpi : π ^ ((3 : ℝ) / 2) * √π = π ^ 2 := by
    rw [sqrt_eq_rpow, ← rpow_add pi_pos]; norm_num
  rw [h4]
  have hpi0 : π ≠ 0 := pi_pos.ne'
  calc 1 / (4 * π ^ 2) * π ^ ((3 : ℝ) / 2) * (8 * X ^ (-((3 : ℝ) / 2)) * (√π / 2))
      = 1 / (4 * π ^ 2) * (π ^ ((3 : ℝ) / 2) * √π) * 4 * X ^ (-((3 : ℝ) / 2)) := by ring
    _ = X ^ (-((3 : ℝ) / 2)) := by rw [hpi]; field_simp

theorem gaussHat_eq {s : ℝ} (hs : 0 < s) (ν : E3) :
    gaussHat s ν = ((π ^ ((3 : ℝ) / 2) * s ^ (-((3 : ℝ) / 2)) *
      exp (-(π ^ 2 * ‖ν‖ ^ 2 / s)) : ℝ) : ℂ) := by
  rw [gaussHat, gc, finrank_E3]
  have hcpow : ((π : ℂ) / (s : ℂ)) ^ (((3 : ℕ) : ℂ) / 2) =
      ((π ^ ((3 : ℝ) / 2) * s ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, show (((3 : ℕ) : ℂ) / 2) = (((3 : ℝ) / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (div_pos pi_pos hs).le, div_rpow pi_pos.le hs.le, div_eq_mul_inv,
      ← rpow_neg hs.le]
  have hsplit : (((π ^ ((3 : ℝ) / 2) * s ^ (-((3 : ℝ) / 2)) * exp (-(π ^ 2 * ‖ν‖ ^ 2 / s)) : ℝ))
      : ℂ) = ((π ^ ((3 : ℝ) / 2) * s ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) *
        Complex.exp ((-(π ^ 2 * ‖ν‖ ^ 2 / s) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul _ (exp _), Complex.ofReal_exp]
  rw [hcpow, hsplit]
  congr 2
  push_cast; ring

theorem fourier_gaugeKer {F : ℝ} (hF : 0 < F) (P : QP) (ν : E3) :
    𝓕 (gaugeKer F P) ν =
      P.eval ν * (((F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2) ^ (-((3 : ℝ) / 2)) : ℝ) : ℂ) := by
  set μt : Measure ℝ := (volume : Measure ℝ).restrict (Ioi 0)
  set e : E3 → ℂ := fun z => Complex.exp (((-2 * π * ⟪z, ν⟫ : ℝ) : ℂ) * Complex.I) with he_def
  have hec : Continuous e := Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_id.inner
      continuous_const))).mul continuous_const)
  have hen : ∀ z, ‖e z‖ = 1 := fun z => Complex.norm_exp_ofReal_mul_I _
  set Kf : ℝ × E3 → ℂ := fun p => e p.2 * gk F P p.1 p.2
  have hKf : Integrable Kf (μt.prod volume) := by
    refine (integrable_gk_prod hF P).norm.mono'
      ((hec.comp continuous_snd).aestronglyMeasurable.mul (aesm_gk F P))
      (Eventually.of_forall fun p => ?_)
    simp only [Kf, norm_mul, hen, one_mul, le_refl]
  have hae_ne : ∀ᵐ z : E3 ∂volume, z ≠ 0 := by rw [ae_iff]; simp
  have hF_eq : 𝓕 (gaugeKer F P) ν = ∫ z : E3, ∫ s, Kf (s, z) ∂μt := by
    rw [Real.fourier_eq']
    refine integral_congr_ae ?_
    filter_upwards [hae_ne] with z hz
    simp only [gaugeKer, hz, ite_false, smul_eq_mul, Kf]
    rw [← integral_const_mul]
  rw [hF_eq, ← integral_integral_swap hKf]
  set M : ℝ := F ^ 2 / 4 + π ^ 2 * ‖ν‖ ^ 2
  have hM : 0 < M := by positivity
  have hinner : ∀ s ∈ Ioi (0 : ℝ), ∫ z : E3, Kf (s, z) =
      P.eval ν * ((1 / (4 * π ^ 2) * π ^ ((3 : ℝ) / 2) *
        (s ^ (-((3 / 2 : ℝ) + 1)) * exp (-(M / s))) : ℝ) : ℂ) := by
    intro s hs
    have hs' : (0 : ℝ) < s := hs
    have h1 : ∫ z : E3, Kf (s, z) =
        ((exp (-(F ^ 2 / (4 * s))) / (4 * π ^ 2) : ℝ) : ℂ) *
          𝓕 (fun z => P.amp s z * gauss s z) ν := by
      rw [Real.fourier_eq', ← integral_const_mul]
      congr 1; funext z
      simp only [Kf, gk, smul_eq_mul, e]
      ring
    rw [h1, fourier_amp_gauss P hs' ν, gaussHat_eq hs' ν]
    have hsr : s ^ (-((3 / 2 : ℝ) + 1)) = s⁻¹ * s ^ (-((3 : ℝ) / 2)) := by
      rw [← rpow_neg_one, ← rpow_add hs']; norm_num
    have hexp : exp (-(F ^ 2 / (4 * s))) * exp (-(π ^ 2 * ‖ν‖ ^ 2 / s)) = exp (-(M / s)) := by
      rw [← exp_add]; congr 1; simp only [M]; field_simp; ring
    rw [hsr, ← hexp]
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs'.ne'
    push_cast
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul]
  congr 1
  rw [integral_complex_ofReal, integral_const_mul, (inv_rpow_exp (by norm_num) hM).2]
  congr 1
  have hMX : M = (F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2) / 4 := by simp only [M]; ring
  rw [hMX, ← const_identity (X := F ^ 2 + 4 * π ^ 2 * ‖ν‖ ^ 2) (by positivity)]

end MathlibExt.Analysis.Scattering.GaugeKernelFrozen3D
