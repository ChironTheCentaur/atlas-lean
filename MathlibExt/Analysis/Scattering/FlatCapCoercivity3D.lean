/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FlatCapSymbol3D
public import MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D

/-!
# Lens-cap coercivity for the Euclidean metric (BR-11g-6, part 2)

`LensCapCarlemanInjectivity3D` proves injectivity of the shell X-ray transform from the hypothesis
`LensCapCoercivity`. This file proves that hypothesis for the Euclidean metric, on every lens cap
whose lower face lies above the core, with no localisation to boxes and no error term.

The cap form with launch weight `e^{-l²} ψ(l)`, `l = ⟪z + d x₀, w⟫ / √h`, has the exact kernel
`h⁻¹ wK ψ (|v| / √h) (δ)`, where `v` is the displacement and `δ = (|p + v|² - |p|²) / 2h` is the
difference of the depths. The Fourier transform in `δ` writes `e^{iτδ}` as a product of a phase at
`p + v` and the conjugate phase at `p`. So the form is an integral over `τ` of convolution forms, of
`u` times a phase, and the symbols of these are bounded below in `FlatCapSymbol3D`. All of them are
nonnegative; those with `τ ∈ [0, 1]` give the lower bound.

## Main results

* `form_eq_integral_freq`: the kernel form is an integral of convolution forms over `τ`.
* `lineForm_coercive`: a convolution form with symbol at least `c / (A + |ξ|²)` controls the square
  of the pairing with a test function in `H¹`.
* `kernel_coercive`: `κ h⁴ (∫ u φ)² ≤ ‖φ‖²_{H¹} · (kernel form of u)`, for `u` bounded with support
  in a fixed ball.
* `capForm_eq_kernel`: the cap form is the kernel form, exactly, also for caps that touch the outer
  sphere.
* `lensCapCoercivity_euclid`: `LensCapCoercivity` for the Euclidean metric.
* `shell_xray_injective_euclid`: a continuous function on the shell `r₀ ≤ |z| ≤ R` whose integrals
  over all chords in the shell vanish is zero.

## What is not proved

* Only the Euclidean metric is treated. The proof uses that lines are straight and that the depth is
  quadratic along them; it says nothing about `LensCapCoercivity` for a curved metric.
* Injectivity of the flat transform is classical. The lower bound has a loss `h⁴` and is not sharp.

## References

No mathematical novelty is claimed. S. Helgason, *The Radon transform on Euclidean spaces, compact
two-point homogeneous spaces and Grassmann manifolds*, Acta Math. 113 (1965), 153–180, for the
support theorem; A. Vasy, *A semiclassical approach to geometric X-ray transforms in the presence of
convexity*, arXiv:2012.14307; G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray
transform*, Invent. Math. 205 (2016), 83–120.
-/

open MeasureTheory Set Filter Topology Real
open scoped ENNReal ComplexConjugate FourierTransform SchwartzMap ContDiff
open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering.FlatCapSymbol3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MathlibExt.Analysis.Scattering.FrozenLaunchCoercivityH1Dual3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.FlatCapCoercivity3D

/-! ## The kernel as a Fourier integral in the depth difference -/

section Inversion

variable {ε : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ}

theorem wK_even (he : ∀ l, ψ (-l) = ψ l) {ρ : ℝ} (hρ : ρ ≠ 0) (l : ℝ) :
    wK ψ ρ (ρ * (l + ρ / 2)) =
      2 / ρ ^ 2 * (ψ l * Real.exp (-l ^ 2) * Real.exp (-(ρ * (l + ρ / 2)))) := by
  have hs : slopeAt ρ (ρ * (l + ρ / 2)) = l := by unfold slopeAt; field_simp; ring
  rw [wK, ← exp_slopeAt hρ, hs, he]; ring

theorem fourier_wK (he : ∀ l, ψ (-l) = ψ l) {ρ : ℝ} (hρ : 0 < ρ) (ν : ℝ) :
    𝓕 (fun X : ℝ => (wK ψ ρ X : ℂ)) ν =
      2 / ρ * profM (fun l => ψ l * Real.exp (-l ^ 2)) (2 * π * ν) ρ := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  rw [Real.fourier_eq']
  set f : ℝ → ℂ := fun X => Complex.exp (((-2 * π * inner ℝ X ν : ℝ) : ℂ) * Complex.I) •
    (wK ψ ρ X : ℂ) with hf
  have h1 : ∫ l : ℝ, f (ρ * (l + ρ / 2)) = (ρ : ℂ)⁻¹ * ∫ X, f X := by
    rw [integral_add_right_eq_self (fun l => f (ρ * l)) (ρ / 2),
      Measure.integral_comp_mul_left f ρ, abs_of_pos (inv_pos.2 hρ), Complex.real_smul]
    push_cast; rfl
  have h2 : ∫ X, f X = ρ * ∫ l : ℝ, f (ρ * (l + ρ / 2)) := by rw [h1]; field_simp
  rw [h2, profM, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun l => ?_)
  simp only [hf, smul_eq_mul]
  rw [wK_even he hρ.ne']
  have e : Complex.exp (-(1 + ((2 * π * ν : ℝ) : ℂ) * Complex.I) * (ρ * l + ρ ^ 2 / 2)) =
      Complex.exp (((-2 * π * inner ℝ (ρ * (l + ρ / 2)) ν : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((-(ρ * (l + ρ / 2)) : ℝ) : ℂ) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring
  rw [e]
  push_cast
  field_simp

variable (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)

include H

theorem profM_decay {ρ : ℝ} (hρ : 0 < ρ) (τ : ℝ) :
    ‖profM (fun l => ψ l * Real.exp (-l ^ 2)) τ ρ‖ ≤ decayC * ε * (1 + (ρ * τ) ^ 2)⁻¹ := by
  have h := H.norm_profM_le' τ hρ.le
  have h0 : 0 ≤ decayC * ε := mul_nonneg decayC_pos.le H.eps_nonneg
  rw [div_eq_mul_inv] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ h0)
  refine inv_anti₀ (by positivity) ?_
  nlinarith [sq_nonneg ρ]

theorem continuous_profM_uncurry :
    Continuous fun q : ℝ × ℝ => profM (fun l => ψ l * Real.exp (-l ^ 2)) q.1 q.2 := by
  have hc := H.cont₀
  have b : ∀ l, |ψ l * Real.exp (-l ^ 2)| ≤ ε * Real.exp (-(3 / 4) * l ^ 2) :=
    fun l => le_of_weighted (H.b₀ l)
  refine continuous_of_dominated (bound := fun l => ε * Real.exp (-(1 / 4) * l ^ 2))
    (fun q => ?_) (fun q => Eventually.of_forall fun l => norm_profile_le b q.1 q.2 l)
    ((integrable_exp_neg_mul_sq (by norm_num)).const_mul ε)
    (Eventually.of_forall fun l => by fun_prop)
  have h2 : Continuous fun l => ((ψ l * Real.exp (-l ^ 2) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp hc
  exact (h2.mul (by fun_prop)).aestronglyMeasurable

theorem integrable_profM_freq {ρ : ℝ} (hρ : 0 < ρ) :
    Integrable fun τ => profM (fun l => ψ l * Real.exp (-l ^ 2)) τ ρ := by
  refine ((integrable_inv_one_add_sq.comp_mul_left' hρ.ne').const_mul (decayC * ε)).mono' ?_
    (Eventually.of_forall fun τ => profM_decay H hρ τ)
  exact ((continuous_profM_uncurry H).comp (by fun_prop :
    Continuous fun τ : ℝ => (τ, ρ))).aestronglyMeasurable

theorem integral_profM_freq (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (X : ℝ) : ∫ τ : ℝ, Complex.exp ((τ * X : ℝ) * Complex.I) *
      profM (fun l => ψ l * Real.exp (-l ^ 2)) τ ρ = ((π * ρ * wK ψ ρ X : ℝ) : ℂ) := by
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  set G : ℝ → ℂ := fun X => (wK ψ ρ X : ℂ) with hG
  have hGc : Continuous G := by
    have : Continuous (wK ψ ρ) := by unfold wK slopeAt; fun_prop
    exact Complex.continuous_ofReal.comp this
  have hGi : Integrable G := by
    have h0 := integrable_profile H.cont₀ (fun l => le_of_weighted (H.b₀ l)) 0 ρ
    have h1 : Integrable fun l : ℝ => G (ρ * (l + ρ / 2)) := by
      refine (h0.const_mul (2 / ρ ^ 2 : ℂ)).congr (Eventually.of_forall fun l => ?_)
      simp only [hG]
      rw [wK_even he hρ.ne']
      push_cast
      rw [zero_mul, add_zero, neg_one_mul, show (ρ * (l + ρ / 2) : ℂ) = ρ * l + ρ ^ 2 / 2 by ring]
    have h2 : Integrable fun l : ℝ => G (ρ * l) := by
      have := h1.comp_sub_right (ρ / 2)
      simpa using this
    exact (integrable_comp_mul_left_iff G hρ.ne').1 h2
  have hF : 𝓕 G = fun ν => 2 / ρ * profM (fun l => ψ l * Real.exp (-l ^ 2)) (2 * π * ν) ρ :=
    funext fun ν => fourier_wK he hρ ν
  have hFi : Integrable (𝓕 G) := by
    rw [hF]
    exact ((integrable_profM_freq H hρ).comp_mul_left' (by positivity : 2 * π ≠ 0)).const_mul _
  have h := congrFun (hGc.fourierInv_fourier_eq hGi hFi) X
  rw [hF, Real.fourierInv_eq'] at h
  set f : ℝ → ℂ := fun τ => Complex.exp ((τ * X : ℝ) * Complex.I) *
      profM (fun l => ψ l * Real.exp (-l ^ 2)) τ ρ with hf
  have h3 := Measure.integral_comp_mul_left f (2 * π)
  rw [abs_of_pos (by positivity), Complex.real_smul] at h3
  have h4 : ∫ ν : ℝ, 2 / ρ * f (2 * π * ν) = wK ψ ρ X := by
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ν => ?_)) h
    simp only [hf, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    rw [mul_left_comm]
    congr 3
    push_cast; ring
  rw [integral_const_mul, h3] at h4
  rw [Complex.ofReal_mul, ← h4]
  push_cast; field_simp

/-- **Inversion**: the `τ`-integral of `Re M_τ` is the symmetrised kernel. -/
theorem integral_re_profM_freq (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) {ρ : ℝ} (hρ : 0 < ρ)
    (X : ℝ) : ∫ τ : ℝ, Complex.exp ((τ * X : ℝ) * Complex.I) *
      ((profM (fun l => ψ l * Real.exp (-l ^ 2)) τ ρ).re : ℂ) =
        ((π * ρ / 2 * (wK ψ ρ X + wK ψ ρ (-X)) : ℝ) : ℂ) := by
  set P : ℝ → ℂ := fun τ => profM (fun l => ψ l * Real.exp (-l ^ 2)) τ ρ with hP
  have hconj : ∀ τ, conj (P τ) = P (-τ) := by
    intro τ
    simp only [hP, profM]
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun l => ?_)
    simp only [map_mul, ← Complex.exp_conj, Complex.conj_ofReal, map_neg, map_add, map_one,
      Complex.conj_I, map_div₀, map_pow, map_ofNat]
    push_cast; ring_nf
  have hPi : Integrable P := integrable_profM_freq H hρ
  have hb : ∀ {f : ℝ → ℂ}, Integrable f → ∀ Y : ℝ,
      Integrable fun τ : ℝ => Complex.exp ((τ * Y : ℝ) * Complex.I) * f τ := fun hf Y =>
    hf.bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun τ => by
      rw [Complex.norm_exp_ofReal_mul_I])
  have h1 := integral_profM_freq H he hψ hρ X
  have h2 := integral_profM_freq H he hψ hρ (-X)
  rw [← integral_neg_eq_self] at h2
  have e : ∫ τ : ℝ, Complex.exp ((τ * X : ℝ) * Complex.I) * ((P τ).re : ℂ) =
      ((∫ τ : ℝ, Complex.exp ((τ * X : ℝ) * Complex.I) * P τ) +
        ∫ τ : ℝ, Complex.exp ((-τ * -X : ℝ) * Complex.I) * P (-τ)) / 2 := by
    rw [← integral_add (hb hPi X), ← integral_div]
    · refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
      simp only
      rw [Complex.re_eq_add_conj, hconj, neg_mul_neg]; ring
    · simp only [neg_mul_neg]; exact hb hPi.comp_neg X
  rw [e, h1, h2]
  push_cast; ring

end Inversion

/-! ## Convolution forms with an elliptic symbol -/

section Convolution

variable {w : E3 → ℝ}

/-- The symbol `ŵ(ξ) = ∫ e^{2πi⟨v, ξ⟩} w(v) dv`. -/
def convSym (w : E3 → ℝ) (ξ : E3) : ℂ :=
  ∫ v, Complex.exp (2 * π * Complex.I * inner ℝ v ξ) * (w v : ℂ)

theorem measurable_self : Measurable fun v : E3 => v := measurable_id

/-- Weighted arithmetic-geometric mean inequality. -/
theorem weighted_am_gm {a b t W : ℝ} (ht : 0 < t) (hW : 0 < W) :
    a * b ≤ (t * (b ^ 2 / W) + W * a ^ 2 / t) / 2 := by
  have key : t * (b ^ 2 / W) + W * a ^ 2 / t - 2 * (a * b) = (t * b - W * a) ^ 2 / (t * W) := by
    field_simp; ring
  have : 0 ≤ (t * b - W * a) ^ 2 / (t * W) := by positivity
  linarith

/-- Cauchy-Schwarz with a weight. -/
theorem weighted_cauchy_schwarz {a b W : E3 → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hW : ∀ x, 0 < W x) (h1 : Integrable fun x => b x ^ 2 / W x)
    (h2 : Integrable fun x => W x * a x ^ 2) :
    (∫ x, a x * b x) ^ 2 ≤ (∫ x, b x ^ 2 / W x) * ∫ x, W x * a x ^ 2 := by
  refine sq_le_mul_of_forall_le (integral_nonneg fun x => mul_nonneg (ha x) (hb x))
    (integral_nonneg fun x => div_nonneg (sq_nonneg _) (hW x).le)
    (integral_nonneg fun x => mul_nonneg (hW x).le (sq_nonneg _)) fun t ht => ?_
  rw [← integral_const_mul, ← integral_div, ← integral_add (h1.const_mul t) (h2.div_const t),
    ← integral_div]
  exact integral_mono_of_nonneg (Eventually.of_forall fun x => mul_nonneg (ha x) (hb x))
    (((h1.const_mul t).add (h2.div_const t)).div_const 2)
    (Eventually.of_forall fun x => weighted_am_gm ht (hW x))

theorem norm_char (v ξ : E3) : ‖Complex.exp (2 * π * Complex.I * inner ℝ v ξ)‖ = 1 := by
  rw [show (2 * π * Complex.I * inner ℝ v ξ : ℂ) = (2 * π * inner ℝ v ξ : ℝ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

theorem norm_convSym_le (w : E3 → ℝ) (ξ : E3) : ‖convSym w ξ‖ ≤ ∫ v, ‖w v‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [norm_mul, norm_char, one_mul, Complex.norm_real]

/-- Plancherel for the convolution form on Schwartz functions. -/
theorem lineForm_schwartz (hw : Integrable w) (f : 𝓢(E3, ℂ)) :
    Integrable (fun ξ => ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) * convSym w ξ) ∧
    lineForm volume w (fun v => v) f f = ∫ ξ, ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) * convSym w ξ := by
  have hf2 : MemLp f 2 := f.memLp 2
  have hwC : Integrable fun v => (w v : ℂ) := hw.ofReal
  have hFi : Integrable fun ξ => ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := (integrable_norm_sq (𝓕 f)).ofReal
  have hI := integrable_formIntegrand (μ := (volume : Measure E3)) hw
    measurable_self hf2 hf2
  set P : E3 × E3 → ℂ := fun q => Complex.exp (2 * π * Complex.I * inner ℝ q.1 q.2) *
    ((w q.1 : ℂ) * ((‖𝓕 f q.2‖ ^ 2 : ℝ) : ℂ)) with hP
  have hPi : Integrable P (volume.prod volume) := by
    refine (hwC.mul_prod hFi).bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun q => ?_)
    rw [norm_char]
  have h1 : ∀ v : E3, ∫ z, formIntegrand w (fun v => v) f f (z, v) = ∫ ξ, P (v, ξ) := by
    intro v
    simp only [formIntegrand, hP]
    calc _ = (w v : ℂ) * ∫ z, conj (f z) * f (z + v) := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun z => by simp only; ring)
      _ = _ := by
          rw [shift_parseval, ← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
          simp only [SchwartzMap.fourier_coe]; ring
  have h2 : ∀ ξ : E3, ∫ v, P (v, ξ) = ((‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) * convSym w ξ := by
    intro ξ
    simp only [hP, convSym]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun v => by simp only; ring)
  refine ⟨hPi.integral_prod_right.congr (Eventually.of_forall h2), ?_⟩
  rw [lineForm_eq_integral hw measurable_self hf2 hf2, integral_prod_symm _ hI]
  simp only [h1]
  rw [integral_integral_swap hPi]
  simp only [h2]

theorem integrable_div_weight {A : ℝ} (hA : 1 ≤ A) (g : 𝓢(E3, ℂ)) :
    Integrable fun ξ => ‖g ξ‖ ^ 2 / (A + ‖ξ‖ ^ 2) := by
  have hp : ∀ ξ : E3, 1 ≤ A + ‖ξ‖ ^ 2 := fun ξ => by nlinarith [sq_nonneg ‖ξ‖]
  refine (integrable_norm_sq g).mono' ?_ (Eventually.of_forall fun ξ => ?_)
  · exact ((g.continuous.norm.pow 2).div (by fun_prop)
      fun ξ => (one_pos.trans_le (hp ξ)).ne').aestronglyMeasurable
  · have := hp ξ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact div_le_self (by positivity) this

/-- **Pairing with `H¹`**, with a parameter: `|∫ φ̄ f|² ≤ A ‖φ‖²_{H¹} ∫ |𝓕 f|² / (A + |ξ|²)`. -/
theorem pairing_le {A : ℝ} (hA : 1 ≤ A) (f φ : 𝓢(E3, ℂ)) :
    ‖∫ x, conj (φ x) * f x‖ ^ 2 ≤ (∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (A + ‖ξ‖ ^ 2)) *
      (A * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2)) := by
  have hp : ∀ ξ : E3, 0 < A + ‖ξ‖ ^ 2 := fun ξ => by positivity
  set I := ∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (A + ‖ξ‖ ^ 2) with hI
  set J := ∫ ξ, (A + ‖ξ‖ ^ 2) * ‖𝓕 φ ξ‖ ^ 2 with hJ
  have hI0 : 0 ≤ I := integral_nonneg fun ξ => by have := hp ξ; positivity
  have hJi : Integrable fun ξ => (A + ‖ξ‖ ^ 2) * ‖𝓕 φ ξ‖ ^ 2 := by
    simp only [add_mul]
    exact ((integrable_norm_sq (𝓕 φ)).const_mul A).add (integrable_norm_sq_mul_sq (𝓕 φ))
  have hIi := integrable_div_weight hA (𝓕 f)
  have hP : ∫ x, conj (φ x) * f x = ∫ ξ, conj (𝓕 φ ξ) * 𝓕 f ξ := by
    have := SchwartzMap.integral_inner_fourier_fourier φ f
    simp only [RCLike.inner_apply'] at this
    exact this.symm
  set X := ∫ ξ, ‖𝓕 φ ξ‖ * ‖𝓕 f ξ‖ with hX
  have hX0 : 0 ≤ X := integral_nonneg fun ξ => by positivity
  have hle : ‖∫ x, conj (φ x) * f x‖ ≤ X := by
    rw [hP]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    simp [X]
  have hJle : J ≤ A * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
    have e : J = A * (∫ x, ‖φ x‖ ^ 2) + ∫ ξ, ‖ξ‖ ^ 2 * ‖𝓕 φ ξ‖ ^ 2 := by
      rw [← SchwartzMap.integral_norm_sq_fourier φ, ← integral_const_mul,
        ← integral_add ((integrable_norm_sq _).const_mul A) (integrable_norm_sq_mul_sq _)]
      simp only [hJ, add_mul]
    have h2 := integral_norm_sq_mul_fourier_le φ
    have h3 : 0 ≤ ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := integral_nonneg fun x => by positivity
    have h4 : 3 / (4 * π ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
    rw [e, mul_add]
    nlinarith
  calc ‖∫ x, conj (φ x) * f x‖ ^ 2 ≤ X ^ 2 := by gcongr
    _ ≤ I * J :=
      weighted_cauchy_schwarz (fun ξ => norm_nonneg _) (fun ξ => norm_nonneg _) hp hIi hJi
    _ ≤ _ := by gcongr

/-- **Convolution with an elliptic symbol of order `-2`.** If `Re ŵ(ξ) ≥ c / (A + |ξ|²)`, then
`c |∫ φ̄ u|² ≤ A ‖φ‖²_{H¹} Re ⟨u, w * u⟩` for `u ∈ L²`, and the form is nonnegative. -/
theorem lineForm_coercive (hw : Integrable w) {A c : ℝ} (hA : 1 ≤ A) (hc : 0 ≤ c)
    (hsym : ∀ ξ, c / (A + ‖ξ‖ ^ 2) ≤ (convSym w ξ).re) {u : E3 → ℂ} (hu : MemLp u 2) :
    0 ≤ (lineForm volume w (fun v => v) u u).re ∧ ∀ φ : 𝓢(E3, ℂ),
      c * ‖∫ x, conj (φ x) * u x‖ ^ 2 ≤
        A * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
          (lineForm volume w (fun v => v) u u).re := by
  have hS : ∀ f : 𝓢(E3, ℂ), c * (∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (A + ‖ξ‖ ^ 2)) ≤
      (lineForm volume w (fun v => v) f f).re := by
    intro f
    obtain ⟨hi, he⟩ := lineForm_schwartz hw f
    rw [he, ← RCLike.re_eq_complex_re, ← integral_re hi, ← integral_const_mul]
    refine integral_mono ((integrable_div_weight hA (𝓕 f)).const_mul c) hi.re fun ξ => ?_
    simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul]
    calc c * (‖𝓕 f ξ‖ ^ 2 / (A + ‖ξ‖ ^ 2)) = ‖𝓕 f ξ‖ ^ 2 * (c / (A + ‖ξ‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsym ξ) (by positivity)
  have hpos : ∀ f : 𝓢(E3, ℂ), 0 ≤ ∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (A + ‖ξ‖ ^ 2) := fun f =>
    integral_nonneg fun ξ => by positivity
  constructor
  · have h := le_of_forall_schwartz (μ := (volume : Measure E3)) hw measurable_self (K := 0)
      (H := 1) (φ := (0 : 𝓢(E3, ℂ))) ((0 : 𝓢(E3, ℂ)).memLp 2) (fun f => by
        rw [zero_mul, one_mul]; exact (mul_nonneg hc (hpos f)).trans (hS f)) hu
    simpa using h
  · intro φ
    have hN : 0 ≤ A * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) :=
      mul_nonneg (by linarith) (add_nonneg (integral_nonneg fun _ => by positivity)
        (integral_nonneg fun _ => by positivity))
    refine le_of_forall_schwartz (μ := (volume : Measure E3)) hw measurable_self (φ.memLp 2)
      (fun f => ?_) hu
    calc c * ‖∫ x, conj (φ x) * f x‖ ^ 2
        ≤ c * ((∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (A + ‖ξ‖ ^ 2)) *
            (A * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left (pairing_le hA f φ) hc
      _ = A * ((∫ x, ‖φ x‖ ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) *
            (c * ∫ ξ, ‖𝓕 f ξ‖ ^ 2 / (A + ‖ξ‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hS f) hN

end Convolution

/-! ## The cap kernel as an integral of convolution forms -/

section Decomposition

variable {ε h T m : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ} {u : E3 → ℝ}

/-- The convolution weight at frequency `τ` and scale `h`. -/
def capW (ψ : ℝ → ℝ) (h τ : ℝ) (v : E3) : ℝ := capKer ψ τ ((√h)⁻¹ • v)

/-- The phase `e^{iτ|p|²/(2h)}`. -/
def phase (h τ : ℝ) (p : E3) : ℂ := Complex.exp ((τ * (‖p‖ ^ 2 / (2 * h)) : ℝ) * Complex.I)

/-- `u` with the phase. -/
def phased (h τ : ℝ) (u : E3 → ℝ) (p : E3) : ℂ := phase h τ p * (u p : ℂ)

theorem norm_phase (h τ : ℝ) (p : E3) : ‖phase h τ p‖ = 1 := Complex.norm_exp_ofReal_mul_I _

theorem capW_eq (hh : 0 < h) (τ : ℝ) (v : E3) :
    capW ψ h τ v = (profM (fun l => ψ l * Real.exp (-l ^ 2)) τ (‖v‖ / √h)).re / (‖v‖ / √h) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  rw [capW, capKer, norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_eq_div]

theorem measurable_capW (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hh : 0 < h) : Measurable fun q : E3 × ℝ => capW ψ h q.2 q.1 := by
  simp only [capW_eq hh]
  have h0 := continuous_profM_uncurry H
  generalize profM (fun l => ψ l * Real.exp (-l ^ 2)) = N at h0 ⊢
  have h2 : Continuous fun q : E3 × ℝ => (q.2, ‖q.1‖ / √h) := by fun_prop
  have h1 : Continuous fun q : E3 × ℝ => N q.2 (‖q.1‖ / √h) := h0.comp h2
  exact (Complex.measurable_re.comp h1.measurable).div (by fun_prop)

theorem abs_capW_le (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hh : 0 < h) (τ : ℝ) {v : E3} (hv : v ≠ 0) :
    |capW ψ h τ v| ≤ decayC * ε / (‖v‖ / √h) * (1 + (‖v‖ / √h * τ) ^ 2)⁻¹ := by
  have hρ : 0 < ‖v‖ / √h := div_pos (norm_pos_iff.2 hv) (Real.sqrt_pos.2 hh)
  rw [capW_eq hh, abs_div, abs_of_pos hρ, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans (profM_decay H hρ τ)) hρ.le

theorem capW_freq (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) (hh : 0 < h) (v : E3) (X : ℝ) :
    ∫ τ : ℝ, Complex.exp ((τ * X : ℝ) * Complex.I) * (capW ψ h τ v : ℂ) =
      ((π / 2 * (wK ψ (‖v‖ / √h) X + wK ψ (‖v‖ / √h) (-X)) : ℝ) : ℂ) := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [capW_eq hh, wK]
  have hρ : 0 < ‖v‖ / √h := div_pos (norm_pos_iff.2 hv) (Real.sqrt_pos.2 hh)
  set ρ := ‖v‖ / √h with hρd
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have h1 := integral_re_profM_freq H he hψ hρ X
  calc _ = ∫ τ : ℝ, (Complex.exp ((τ * X : ℝ) * Complex.I) *
        ((profM (fun l => ψ l * Real.exp (-l ^ 2)) τ ρ).re : ℂ)) / ρ := by
        refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
        simp only
        rw [capW_eq hh, Complex.ofReal_div, mul_div_assoc]
    _ = _ := by
        rw [integral_div, h1]; push_cast; field_simp

theorem integrable_ball_div_sq (T : ℝ) : Integrable fun v : E3 =>
    (Metric.closedBall (0 : E3) T).indicator (fun _ => (1 : ℝ)) v / ‖v‖ ^ 2 := by
  set f : ℝ → ℝ := fun y => (Iic T).indicator (fun _ => (1 : ℝ)) y / y ^ 2 with hf
  have e : (fun v : E3 => (Metric.closedBall (0 : E3) T).indicator (fun _ => (1 : ℝ)) v /
      ‖v‖ ^ 2) = fun v => f ‖v‖ := by
    funext v
    simp only [hf, indicator, Metric.mem_closedBall, dist_zero_right, mem_Iic]
  rw [e, integrable_fun_norm_addHaar (volume : Measure E3) (f := f),
    show Module.finrank ℝ E3 = 3 by simp]
  have h1 : IntegrableOn ((Iic T).indicator fun _ => (1 : ℝ)) (Ioi 0) := by
    rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
      Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact integrableOn_const (by simp)
  refine IntegrableOn.congr_fun h1 (fun y hy => ?_) measurableSet_Ioi
  have hy : 0 < y := hy
  simp only [hf, smul_eq_mul]
  field_simp

theorem integrable_capW_freq (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hh : 0 < h) {v : E3} (hv : v ≠ 0) : Integrable fun τ => capW ψ h τ v := by
  have hρ : 0 < ‖v‖ / √h := div_pos (norm_pos_iff.2 hv) (Real.sqrt_pos.2 hh)
  refine ((integrable_inv_one_add_sq.comp_mul_left' hρ.ne').const_mul
    (decayC * ε / (‖v‖ / √h))).mono' ?_ (Eventually.of_forall fun τ => abs_capW_le H hh τ hv)
  exact ((measurable_capW H hh).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem integral_abs_capW_le (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hh : 0 < h) {v : E3} (hv : v ≠ 0) :
    ∫ τ, |capW ψ h τ v| ≤ decayC * ε * π * h / ‖v‖ ^ 2 := by
  have hn := norm_pos_iff.2 hv
  have hρ : 0 < ‖v‖ / √h := div_pos hn (Real.sqrt_pos.2 hh)
  calc _ ≤ ∫ τ : ℝ, decayC * ε / (‖v‖ / √h) * (1 + (‖v‖ / √h * τ) ^ 2)⁻¹ :=
        integral_mono (integrable_capW_freq H hh hv).abs
          ((integrable_inv_one_add_sq.comp_mul_left' hρ.ne').const_mul _)
          fun τ => abs_capW_le H hh τ hv
    _ = decayC * ε * π / (‖v‖ / √h) ^ 2 := by
        rw [integral_const_mul, Measure.integral_comp_mul_left (fun x => (1 + x ^ 2)⁻¹),
          integral_univ_inv_one_add_sq, abs_of_pos (inv_pos.2 hρ), smul_eq_mul]
        field_simp
    _ = _ := by rw [div_pow, Real.sq_sqrt hh.le]; field_simp

/-- The weight, cut off to a ball, is integrable in `(v, τ)`. -/
theorem integrable_capW_ball (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hh : 0 < h) (T : ℝ) : Integrable (fun q : E3 × ℝ =>
      (Metric.closedBall (0 : E3) T).indicator (fun _ => (1 : ℝ)) q.1 * |capW ψ h q.2 q.1|)
      (volume.prod volume) := by
  set χ : E3 → ℝ := (Metric.closedBall (0 : E3) T).indicator fun _ => (1 : ℝ) with hχ
  have hχm : Measurable χ := measurable_const.indicator Metric.isClosed_closedBall.measurableSet
  have hχ0 : ∀ v, 0 ≤ χ v := fun v => indicator_nonneg (fun _ _ => zero_le_one) v
  have hNm : Measurable fun q : E3 × ℝ => χ q.1 * |capW ψ h q.2 q.1| :=
    (hχm.comp measurable_fst).mul (measurable_capW H hh).abs
  have hne : ∀ᵐ v : E3, v ≠ 0 := by simp [ae_iff]
  have hdom : Integrable fun v : E3 => decayC * ε * π * h * (χ v / ‖v‖ ^ 2) :=
    (integrable_ball_div_sq T).const_mul _
  refine (integrable_prod_iff hNm.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · filter_upwards [hne] with v hv
    exact (integrable_capW_freq H hh hv).abs.const_mul _
  · refine hdom.mono' hNm.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable ?_
    filter_upwards [hne] with v hv
    rw [Real.norm_of_nonneg (integral_nonneg fun τ => norm_nonneg _)]
    have e : ∀ τ, ‖χ v * |capW ψ h τ v|‖ = χ v * |capW ψ h τ v| := fun τ =>
      Real.norm_of_nonneg (mul_nonneg (hχ0 v) (abs_nonneg _))
    simp only [e]
    rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left (integral_abs_capW_le H hh hv) (hχ0 v)).trans_eq ?_
    ring

end Decomposition

section Fubini

variable {ε h T m : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ} {u : E3 → ℝ}

/-- Depth difference over `h`, for the displacement `v` from `z`. -/
def depthDiff (h : ℝ) (z v : E3) : ℝ := (‖z + v‖ ^ 2 - ‖z‖ ^ 2) / (2 * h)

/-- The integrand on `(ℝ³ × ℝ³) × ℝ`. -/
def fullInt (ψ : ℝ → ℝ) (h : ℝ) (u : E3 → ℝ) (q : (E3 × E3) × ℝ) : ℂ :=
  formIntegrand (capW ψ h q.2) (fun v => v) (phased h q.2 u) (phased h q.2 u) q.1

theorem conj_phase_mul (h τ : ℝ) (z v : E3) : conj (phase h τ z) * phase h τ (z + v) =
    Complex.exp ((τ * depthDiff h z v : ℝ) * Complex.I) := by
  rw [phase, phase, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, depthDiff]
  push_cast; ring

theorem fullInt_eq (q : (E3 × E3) × ℝ) : fullInt ψ h u q =
    (u q.1.1 * u (q.1.1 + q.1.2) : ℝ) *
      (Complex.exp ((q.2 * depthDiff h q.1.1 q.1.2 : ℝ) * Complex.I) *
        (capW ψ h q.2 q.1.2 : ℂ)) := by
  simp only [fullInt, formIntegrand, phased, map_mul, Complex.conj_ofReal]
  rw [← conj_phase_mul]; push_cast; ring

theorem measurable_depthDiff (h : ℝ) : Measurable fun q : E3 × E3 => depthDiff h q.1 q.2 := by
  unfold depthDiff; fun_prop

theorem integrable_capKer (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (τ : ℝ) : Integrable (capKer ψ τ) :=
  (integrable_re (H.integrable_radK τ).1).congr (Eventually.of_forall fun v => radK_re _ _ v)

theorem integrable_capW (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hh : 0 < h) (τ : ℝ) : Integrable (capW ψ h τ) :=
  (integrable_comp_smul_iff volume (capKer ψ τ)
    (inv_ne_zero (Real.sqrt_pos.2 hh).ne')).2 (integrable_capKer H τ)

theorem measurable_product {X : Type*} [MeasurableSpace X] {a t d w : X → ℝ} (ha : Measurable a)
    (ht : Measurable t) (hd : Measurable d) (hw : Measurable w) :
    Measurable fun x => (a x : ℂ) * (Complex.exp ((t x * d x : ℝ) * Complex.I) * (w x : ℂ)) := by
  fun_prop

theorem measurable_fullInt (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hh : 0 < h) (hu : Measurable u) : Measurable (fullInt ψ h u) := by
  have e : fullInt ψ h u = fun q => (u q.1.1 * u (q.1.1 + q.1.2) : ℝ) *
      (Complex.exp ((q.2 * depthDiff h q.1.1 q.1.2 : ℝ) * Complex.I) *
        (capW ψ h q.2 q.1.2 : ℂ)) := funext fullInt_eq
  rw [e]
  have h1 : Measurable fun q : (E3 × E3) × ℝ => capW ψ h q.2 q.1.2 := by
    have h0 := measurable_capW H hh
    generalize capW ψ h = N at h0 ⊢
    have h2 : Measurable fun q : (E3 × E3) × ℝ => (q.1.2, q.2) := by fun_prop
    exact h0.comp h2
  have h2 : Measurable fun q : (E3 × E3) × ℝ => depthDiff h q.1.1 q.1.2 :=
    (measurable_depthDiff h).comp measurable_fst
  have h3 : Measurable fun q : (E3 × E3) × ℝ => u q.1.1 * u (q.1.1 + q.1.2) :=
    (hu.comp (by fun_prop)).mul (hu.comp (by fun_prop))
  exact measurable_product h3 measurable_snd h2 h1

theorem integrable_fullInt (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hh : 0 < h) (hu : Measurable u) (hm : ∀ z, |u z| ≤ m) (hT : ∀ z, T < ‖z‖ → u z = 0) :
    Integrable (fullInt ψ h u) ((volume.prod volume).prod volume) := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  set a : E3 → ℝ := (Metric.closedBall (0 : E3) T).indicator fun _ => (1 : ℝ) with ha
  have hai : Integrable a := (integrable_indicator_iff Metric.isClosed_closedBall.measurableSet).2
    (integrableOn_const (isCompact_closedBall (0 : E3) T).measure_lt_top.ne)
  have hD := ((hai.const_mul (m ^ 2)).mul_prod (integrable_capW_ball H hh (2 * T)))
  have hD' := (measurePreserving_prodAssoc (volume : Measure E3) (volume : Measure E3)
    (volume : Measure ℝ)).integrable_comp_of_integrable hD
  refine hD'.mono' (measurable_fullInt H hh hu).aestronglyMeasurable
    (Eventually.of_forall fun q => ?_)
  obtain ⟨⟨z, v⟩, τ⟩ := q
  rw [fullInt_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
  simp only [Function.comp_apply, MeasurableEquiv.prodAssoc, MeasurableEquiv.coe_mk,
    Equiv.prodAssoc_apply]
  by_cases h1 : u z = 0
  · rw [h1, abs_zero, zero_mul, zero_mul]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _))
      (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _))
  by_cases h2 : u (z + v) = 0
  · rw [h2, abs_zero, mul_zero, zero_mul]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _))
      (mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (abs_nonneg _))
  have n1 : ‖z‖ ≤ T := not_lt.1 fun hc => h1 (hT z hc)
  have n2 : ‖z + v‖ ≤ T := not_lt.1 fun hc => h2 (hT _ hc)
  have n3 : ‖v‖ ≤ 2 * T := by
    have := norm_sub_le (z + v) z
    rw [add_sub_cancel_left] at this; linarith
  rw [ha, indicator_of_mem (by simpa using n1), indicator_of_mem (by simpa using n3), mul_one,
    one_mul, sq]
  gcongr
  · exact hm z
  · exact hm _

theorem measurable_phased (h τ : ℝ) (hu : Measurable u) : Measurable (phased h τ u) := by
  have : Measurable (phase h τ) := by unfold phase; fun_prop
  exact this.mul (Complex.measurable_ofReal.comp hu)

theorem memLp_phased (h τ : ℝ) (hu : Measurable u) (hm : ∀ z, |u z| ≤ m)
    (hT : ∀ z, T < ‖z‖ → u z = 0) : MemLp (phased h τ u) 2 := by
  refine HasCompactSupport.memLp_of_bound ?_ (measurable_phased h τ hu).aestronglyMeasurable m
    (Eventually.of_forall fun z => ?_)
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : E3) T) fun z hz => ?_
    rw [phased, hT z (by simpa using hz)]; simp
  · rw [phased, norm_mul, norm_phase, one_mul, Complex.norm_real]; exact hm z

/-- The `τ`-integral of the integrand. -/
theorem fullInt_freq (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) (hh : 0 < h) (q : E3 × E3) :
    ∫ τ, fullInt ψ h u (q, τ) = ((π / 2 * (u q.1 * u (q.1 + q.2) *
      (wK ψ (‖q.2‖ / √h) (depthDiff h q.1 q.2) + wK ψ (‖q.2‖ / √h) (-depthDiff h q.1 q.2))) :
        ℝ) : ℂ) := by
  simp only [fullInt_eq]
  rw [integral_const_mul, capW_freq H he hψ hh]
  push_cast; ring

/-- Exchanging the two points: `(z, v) ↦ (z + v, -v)` preserves the measure. -/
theorem measurePreserving_exchange :
    MeasurePreserving (fun q : E3 × E3 => (q.1 + q.2, -q.2)) (volume.prod volume)
      (volume.prod volume) := by
  have h := (measurePreserving_prod_neg_add_swap (volume : Measure E3) (volume : Measure E3)).comp
    (measurePreserving_prod_add (volume : Measure E3) (volume : Measure E3))
  convert h using 1
  funext q
  simp only [Function.comp_apply]
  congr 1
  abel

/-- **The cap form is an integral of convolution forms.** -/
theorem form_eq_integral_freq (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (hh : 0 < h)
    (hu : Measurable u) (hm : ∀ z, |u z| ≤ m) (hT : ∀ z, T < ‖z‖ → u z = 0) :
    Integrable (fun τ => (lineForm volume (capW ψ h τ) (fun v => v) (phased h τ u)
      (phased h τ u)).re) ∧
    ∫ τ, (lineForm volume (capW ψ h τ) (fun v => v) (phased h τ u) (phased h τ u)).re =
      π * ∫ z, ∫ v, u z * u (z + v) * wK ψ (‖v‖ / √h) (depthDiff h z v) := by
  have hF := integrable_fullInt H hh hu hm hT
  have hLF : ∀ τ, ∫ q, fullInt ψ h u (q, τ) ∂(volume.prod volume) =
      lineForm volume (capW ψ h τ) (fun v => v) (phased h τ u) (phased h τ u) := by
    intro τ
    have hL := memLp_phased h τ hu hm hT
    exact (lineForm_eq_integral (integrable_capW H hh τ) measurable_self hL hL).symm
  have hre : ∀ τ, (∫ q, fullInt ψ h u (q, τ) ∂(volume.prod volume)).re =
      (lineForm volume (capW ψ h τ) (fun v => v) (phased h τ u) (phased h τ u)).re :=
    fun τ => by rw [hLF]
  have hi : Integrable fun τ => ∫ q, fullInt ψ h u (q, τ) ∂(volume.prod volume) :=
    hF.integral_prod_right
  refine ⟨hi.re.congr (Eventually.of_forall hre), ?_⟩
  simp only [← hre]
  have hswap := integral_integral_swap (f := fun q τ => fullInt ψ h u (q, τ)) hF
  rw [show (∫ τ, (∫ q, fullInt ψ h u (q, τ) ∂(volume.prod volume)).re) =
    (∫ τ, ∫ q, fullInt ψ h u (q, τ) ∂(volume.prod volume)).re from integral_re hi, ← hswap]
  simp only [fullInt_freq H he hψ hh]
  rw [integral_complex_ofReal, Complex.ofReal_re, integral_const_mul]
  set A : E3 × E3 → ℝ := fun q => u q.1 * u (q.1 + q.2) *
    wK ψ (‖q.2‖ / √h) (depthDiff h q.1 q.2) with hA
  set B : E3 × E3 → ℝ := fun q => u q.1 * u (q.1 + q.2) *
    wK ψ (‖q.2‖ / √h) (-depthDiff h q.1 q.2) with hB
  have hw0 : ∀ ρ X, 0 ≤ wK ψ ρ X := fun ρ X => by
    unfold wK; have := h0 (slopeAt ρ X); have := h0 (-slopeAt ρ X); positivity
  have hSi : Integrable (fun q => A q + B q) (volume.prod volume) := by
    have h1 : Integrable (fun q => ∫ τ, fullInt ψ h u (q, τ)) (volume.prod volume) :=
      hF.integral_prod_left
    simp only [fullInt_freq H he hψ hh] at h1
    have h2 := (h1.re).const_mul (2 / π)
    refine h2.congr (Eventually.of_forall fun q => ?_)
    simp only [hA, hB, RCLike.re_eq_complex_re, Complex.ofReal_re]
    field_simp
  have hAm : Measurable A := by
    have h1 : Measurable fun q : E3 × E3 => ‖q.2‖ / √h := by fun_prop
    exact ((hu.comp measurable_fst).mul (hu.comp (by fun_prop))).mul
      (measurable_comp_two (measurable_wK hψ) h1 (measurable_depthDiff h))
  have hAi : Integrable A (volume.prod volume) := by
    refine hSi.mono hAm.aestronglyMeasurable (Eventually.of_forall fun q => ?_)
    simp only [hA, hB, ← mul_add]
    rw [norm_mul _ (wK _ _ _), norm_mul _ (_ + _), Real.norm_of_nonneg (hw0 _ _),
      Real.norm_of_nonneg (add_nonneg (hw0 _ _) (hw0 _ _))]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (hw0 _ _)) (norm_nonneg _)
  have hBA : ∀ q, B q = A (q.1 + q.2, -q.2) := by
    intro q
    simp only [hA, hB, norm_neg, depthDiff, add_neg_cancel_right]
    rw [mul_comm (u q.1)]
    congr 2; ring
  have hme : MeasurableEmbedding fun q : E3 × E3 => (q.1 + q.2, -q.2) := by
    have hinv : Function.Involutive fun q : E3 × E3 => (q.1 + q.2, -q.2) := fun q => by simp
    exact (MeasurableEquiv.ofInvolutive _ hinv (by fun_prop)).measurableEmbedding
  have hBint : ∫ q, B q ∂(volume.prod volume) = ∫ q, A q ∂(volume.prod volume) := by
    simp only [hBA]
    exact measurePreserving_exchange.integral_comp hme A
  have hBi : Integrable B (volume.prod volume) := by
    have : B = fun q => (A q + B q) - A q := by funext q; ring
    rw [this]; exact hSi.sub hAi
  have hsum : ∫ q : E3 × E3, u q.1 * u (q.1 + q.2) * (wK ψ (‖q.2‖ / √h) (depthDiff h q.1 q.2) +
      wK ψ (‖q.2‖ / √h) (-depthDiff h q.1 q.2)) ∂(volume.prod volume) =
        2 * ∫ q, A q ∂(volume.prod volume) := by
    simp only [mul_add]
    rw [integral_add hAi hBi, hBint]; ring
  rw [hsum, integral_prod _ hAi]
  ring

end Fubini

/-! ## The estimate against test functions -/

section Duality

variable {ε h T m : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ} {u : E3 → ℝ}

theorem convSym_capW (hh : 0 < h) (τ : ℝ) (ξ : E3) :
    convSym (capW ψ h τ) ξ = ((√h ^ 3 : ℝ) : ℂ) * convSym (capKer ψ τ) (√h • ξ) := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have h1 := Measure.integral_comp_inv_smul (volume : Measure E3)
    (fun v => Complex.exp (2 * π * Complex.I * inner ℝ v (√h • ξ)) * (capKer ψ τ v : ℂ)) √h
  rw [show Module.finrank ℝ E3 = 3 by simp, abs_of_pos (by positivity), Complex.real_smul] at h1
  rw [convSym, convSym, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [capW]
  rw [real_inner_smul_left, real_inner_smul_right, inv_mul_cancel_left₀ hs.ne']

theorem capW_symbol_lower {c : ℝ} (hc : 0 ≤ c)
    (hsym : ∀ τ (ξ : E3), c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ (convSym (capKer ψ τ) ξ).re)
    (hh : 0 < h) (h1 : h ≤ 1) (τ : ℝ) (ξ : E3) :
    √h ^ 3 * c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ (convSym (capW ψ h τ) ξ).re := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  rw [convSym_capW hh, Complex.re_ofReal_mul, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (hsym τ _)) (by positivity)
  refine div_le_div_of_nonneg_left hc (by positivity) ?_
  rw [norm_smul, mul_pow, Real.norm_of_nonneg hs.le, Real.sq_sqrt hh.le]
  have := mul_le_of_le_one_left (sq_nonneg ‖ξ‖) h1
  linarith

theorem contDiff_phase (h τ : ℝ) : ContDiff ℝ ∞ (phase h τ) := by
  have h1 : ContDiff ℝ ∞ fun p : E3 => ((τ * (‖p‖ ^ 2 / (2 * h)) : ℝ) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul ((contDiff_norm_sq ℝ).div_const _))
  exact (h1.mul contDiff_const).cexp

theorem norm_fderiv_phase_le (hh : 0 < h) {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) (p : E3) :
    ‖fderiv ℝ (phase h τ) p‖ ≤ ‖p‖ / h := by
  have d1 : HasFDerivAt (fun p : E3 => τ * (‖p‖ ^ 2 / (2 * h)))
      ((τ / h) • innerSL ℝ p) p := by
    have := ((hasStrictFDerivAt_norm_sq p).hasFDerivAt.const_mul (τ / (2 * h)))
    refine (this.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    · ext v
      simp only [smul_apply, smul_eq_mul, innerSL_apply_apply, nsmul_eq_mul]
      push_cast; field_simp
    · simp only; ring
  have d2 := ((Complex.ofRealCLM.hasFDerivAt.comp p d1).mul_const Complex.I).cexp
  have d3 : HasFDerivAt (phase h τ) _ p := d2
  rw [d3.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [smul_apply, norm_smul]
  have e1 : ‖Complex.exp ((Complex.ofRealCLM ∘ fun p : E3 => τ * (‖p‖ ^ 2 / (2 * h))) p *
      Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  rw [e1, one_mul]
  have e2 : ∀ L : E3 →L[ℝ] ℂ, ‖(Complex.I • L) v‖ = ‖L v‖ := fun L => by
    rw [smul_apply, norm_smul, Complex.norm_I, one_mul]
  rw [e2, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real, smul_apply,
    innerSL_apply_apply, norm_smul, Real.norm_of_nonneg (div_nonneg h0 hh.le)]
  calc τ / h * ‖inner ℝ p v‖ ≤ 1 / h * (‖p‖ * ‖v‖) := by
        gcongr; exact norm_inner_le_norm p v
    _ = _ := by ring

theorem norm_fderiv_ofReal_le {g : E3 → ℝ} {p : E3} (hg : DifferentiableAt ℝ g p) :
    ‖fderiv ℝ (fun p => (g p : ℂ)) p‖ ≤ ‖fderiv ℝ g p‖ := by
  have d := (Complex.ofRealCLM.hasFDerivAt (x := g p)).comp p hg.hasFDerivAt
  have d' : HasFDerivAt (fun p => (g p : ℂ)) (Complex.ofRealCLM ∘L fderiv ℝ g p) p := d
  rw [d'.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  rw [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real]
  exact (fderiv ℝ g p).le_opNorm v

theorem integrable_test {φ : E3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => φ x ^ 2) ∧ Integrable fun x => ‖fderiv ℝ φ x‖ ^ 2 := by
  constructor
  · exact Continuous.integrable_of_hasCompactSupport (by have := hφ.continuous; fun_prop)
      (hφc.comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  · have h1 := hφ.continuous_fderiv (n := ∞) (by simp)
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hφc.fderiv ℝ).comp_left (g := fun x => ‖x‖ ^ 2) (by simp))

theorem sq_bound {a b M h : ℝ} (hM : 1 ≤ M) :
    (h⁻¹ * (a + M * |b|)) ^ 2 ≤ 2 * M ^ 2 / h ^ 2 * (b ^ 2 + a ^ 2) := by
  have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
  calc _ = (h ^ 2)⁻¹ * (a + M * |b|) ^ 2 := by rw [mul_pow, inv_pow]
    _ ≤ (h ^ 2)⁻¹ * (2 * M ^ 2 * (b ^ 2 + a ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← sq_abs b]
        nlinarith [sq_nonneg (a - M * |b|), mul_le_mul_of_nonneg_right hM2 (sq_nonneg a)]
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem test_integrals {M : ℝ} (hM : 1 ≤ M) (hh : 0 < h) (hh1 : h ≤ 1) {φ : E3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) {Φ : 𝓢(E3, ℂ)} (b₀ : ∀ x, ‖Φ x‖ ≤ |φ x|)
    (b₁ : ∀ x, ‖fderiv ℝ Φ x‖ ≤ h⁻¹ * (‖fderiv ℝ φ x‖ + M * |φ x|)) :
    (∫ x, ‖Φ x‖ ^ 2) + (∫ x, ‖fderiv ℝ Φ x‖ ^ 2) ≤
      (2 * M ^ 2 + 1) / h ^ 2 * ((∫ x, φ x ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
  obtain ⟨i1, i2⟩ := integrable_test hφ hφc
  have c1 : ∫ x, ‖Φ x‖ ^ 2 ≤ 1 / h ^ 2 * ∫ x, φ x ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_norm_sq _) (i1.const_mul _) fun x => ?_
    have b1 : ‖Φ x‖ ^ 2 ≤ φ x ^ 2 := by
      rw [← sq_abs (φ x)]; exact pow_le_pow_left₀ (norm_nonneg _) (b₀ x) 2
    refine b1.trans (le_mul_of_one_le_left (sq_nonneg _) ?_)
    rw [one_le_div (by positivity)]; exact pow_le_one₀ hh.le hh1
  have c2 : ∫ x, ‖fderiv ℝ Φ x‖ ^ 2 ≤
      2 * M ^ 2 / h ^ 2 * ((∫ x, φ x ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
    rw [← integral_add i1 i2, ← integral_const_mul]
    exact integral_mono (integrable_norm_fderiv_sq _) ((i1.add i2).const_mul _) fun x =>
      (pow_le_pow_left₀ (norm_nonneg _) (b₁ x) 2).trans (sq_bound hM)
  have c3 : 0 ≤ 1 / h ^ 2 * ∫ x, ‖fderiv ℝ φ x‖ ^ 2 :=
    mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)
  have e : (2 * M ^ 2 + 1) / h ^ 2 * ((∫ x, φ x ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) =
      1 / h ^ 2 * (∫ x, φ x ^ 2) + 2 * M ^ 2 / h ^ 2 *
        ((∫ x, φ x ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) +
          1 / h ^ 2 * ∫ x, ‖fderiv ℝ φ x‖ ^ 2 := by ring
  rw [e]; linarith

/-- A test function with the phase and a cut-off, as a Schwartz function. -/
theorem exists_test (T : ℝ) (hT0 : 0 < T) : ∃ C : ℝ, 0 < C ∧ ∀ h τ : ℝ, 0 < h → h ≤ 1 → 0 ≤ τ →
    τ ≤ 1 → ∀ φ : E3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → ∃ Φ : 𝓢(E3, ℂ),
      (∀ p, ‖p‖ ≤ T → Φ p = phase h τ p * (φ p : ℂ)) ∧
      (∫ x, ‖Φ x‖ ^ 2) + (∫ x, ‖fderiv ℝ Φ x‖ ^ 2) ≤
        C / h ^ 2 * ((∫ x, φ x ^ 2) + ∫ x, ‖fderiv ℝ φ x‖ ^ 2) := by
  let B : ContDiffBump (0 : E3) := ⟨T, T + 1, hT0, by linarith⟩
  have hB : ContDiff ℝ ∞ B := B.contDiff
  obtain ⟨L, hL⟩ := (B.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (hB.continuous_fderiv (by simp))
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  set M := L + T + 1 with hM
  have hM1 : 1 ≤ M := by linarith
  refine ⟨2 * M ^ 2 + 1, by positivity, fun h τ hh hh1 h0 h1 φ hφ hφc => ?_⟩
  set g : E3 → ℝ := fun p => B p * φ p with hg
  have hgd : ContDiff ℝ ∞ g := hB.mul hφ
  have hgc : HasCompactSupport g := hφc.mul_left
  set Ψ : E3 → ℂ := fun p => phase h τ p * (g p : ℂ) with hΨ
  have hgC : ContDiff ℝ ∞ fun p => (g p : ℂ) := Complex.ofRealCLM.contDiff.comp hgd
  have hΨd : ContDiff ℝ ∞ Ψ := (contDiff_phase h τ).mul hgC
  have hΨc : HasCompactSupport Ψ :=
    (hgc.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero).mul_left
  have hB0 : ∀ p, |B p| ≤ 1 := fun p => by rw [abs_of_nonneg B.nonneg]; exact B.le_one
  have hgφ : ∀ p, |g p| ≤ |φ p| := fun p => by
    rw [hg, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hB0 p)
  have hgp : ∀ p, |g p| * ‖p‖ ≤ (T + 1) * |φ p| := fun p => by
    by_cases hp : ‖p‖ ≤ T + 1
    · rw [mul_comm]; exact mul_le_mul hp (hgφ p) (abs_nonneg _) (by linarith)
    · have : B p = 0 := B.zero_of_le_dist (by rw [dist_zero_right]; exact (not_le.1 hp).le)
      rw [hg]; simp only [this, zero_mul, abs_zero]; positivity
  have hDg : ∀ p, ‖fderiv ℝ g p‖ ≤ ‖fderiv ℝ φ p‖ + L * |φ p| := fun p => by
    have e := fderiv_fun_mul (hB.differentiable (by simp) p) (hφ.differentiable (by simp) p)
    rw [hg, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_comm |φ p|]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (hB0 p))
      (mul_le_mul_of_nonneg_right (hL p) (abs_nonneg _))
  have hDΨ : ∀ p, ‖fderiv ℝ Ψ p‖ ≤ h⁻¹ * (‖fderiv ℝ φ p‖ + M * |φ p|) := fun p => by
    have e := fderiv_fun_mul ((contDiff_phase h τ).differentiable (by simp) p)
      (hgC.differentiable (by simp) p)
    rw [hΨ, e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, norm_phase, one_mul, Complex.norm_real, Real.norm_eq_abs]
    have a1 := norm_fderiv_phase_le hh h0 h1 p
    have a2 : 1 ≤ h⁻¹ := (one_le_inv₀ hh).2 hh1
    have a3 : |g p| * ‖fderiv ℝ (phase h τ) p‖ ≤ h⁻¹ * ((T + 1) * |φ p|) := by
      calc _ ≤ |g p| * (‖p‖ / h) := mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
        _ = h⁻¹ * (|g p| * ‖p‖) := by rw [div_eq_inv_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hgp p) (by positivity)
    have a4 : ‖fderiv ℝ φ p‖ + L * |φ p| ≤ h⁻¹ * (‖fderiv ℝ φ p‖ + L * |φ p|) :=
      le_mul_of_one_le_left (by positivity) a2
    calc _ ≤ h⁻¹ * (‖fderiv ℝ φ p‖ + L * |φ p|) + h⁻¹ * ((T + 1) * |φ p|) :=
          add_le_add
            (((norm_fderiv_ofReal_le (hgd.differentiable (by simp) p)).trans (hDg p)).trans a4) a3
      _ = _ := by rw [hM]; ring
  refine ⟨hΨc.toSchwartzMap hΨd, fun p hp => ?_, ?_⟩
  · change phase h τ p * ((B p * φ p : ℝ) : ℂ) = _
    rw [B.one_of_mem_closedBall (by simpa using hp), one_mul]
  · refine test_integrals hM1 hh hh1 hφ hφc (fun x => ?_) hDΨ
    change ‖phase h τ x * (g x : ℂ)‖ ≤ _
    rw [norm_mul, norm_phase, one_mul, Complex.norm_real]
    exact hgφ x

end Duality

/-! ## The full estimate -/

section Main

variable {ε h T m c : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ} {u : E3 → ℝ}

/-- The estimate at one frequency `τ ∈ [0, 1]`. -/
theorem freq_estimate (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (hc : 0 ≤ c) (hsym : ∀ τ (ξ : E3), c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ (convSym (capKer ψ τ) ξ).re)
    (hh : 0 < h) (h1 : h ≤ 1) (hu : Measurable u) (hm : ∀ z, |u z| ≤ m)
    (hT : ∀ z, T < ‖z‖ → u z = 0) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) {φ : E3 → ℝ} {N : ℝ}
    {Φ : 𝓢(E3, ℂ)} (hΦ : ∀ p, ‖p‖ ≤ T → Φ p = phase h τ p * (φ p : ℂ))
    (hN : (∫ x, ‖Φ x‖ ^ 2) + (∫ x, ‖fderiv ℝ Φ x‖ ^ 2) ≤ N / h ^ 2) :
    c * h ^ 4 * (∫ z, u z * φ z) ^ 2 ≤ 2 * N *
      (lineForm volume (capW ψ h τ) (fun v => v) (phased h τ u) (phased h τ u)).re := by
  obtain ⟨hpos, hco⟩ := lineForm_coercive (integrable_capW H hh τ) (A := 1 + τ ^ 2)
    (by nlinarith [sq_nonneg τ]) (by positivity) (capW_symbol_lower hc hsym hh h1 τ)
    (memLp_phased h τ hu hm hT)
  set q := (lineForm volume (capW ψ h τ) (fun v => v) (phased h τ u) (phased h τ u)).re
  have e : ∫ x, conj (Φ x) * phased h τ u x = ((∫ z, u z * φ z : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    by_cases hx : ‖x‖ ≤ T
    · have hp : conj (phase h τ x) * phase h τ x = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_phase]; simp
      rw [hΦ x hx, phased, map_mul, Complex.conj_ofReal]
      push_cast
      linear_combination ((u x : ℂ) * φ x) * hp
    · rw [phased, hT x (not_le.1 hx)]; simp
  have h2 := hco Φ
  rw [e, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h2
  set I := ∫ z, u z * φ z
  have hN0 : 0 ≤ N / h ^ 2 := le_trans (add_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity)) hN
  have h3 : √h ^ 3 * c * I ^ 2 ≤ 2 * (N / h ^ 2) * q := by
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ hpos)
    exact mul_le_mul (by nlinarith) hN (add_nonneg (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity)) (by norm_num)
  have h4 : h ^ 2 ≤ √h ^ 3 := by
    have e1 : √h ^ 4 = h ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hh.le]
    rw [← e1]
    exact pow_le_pow_of_le_one (Real.sqrt_nonneg _) (Real.sqrt_le_one.2 h1) (by norm_num)
  calc c * h ^ 4 * I ^ 2 = h ^ 2 * (h ^ 2 * c * I ^ 2) := by ring
    _ ≤ h ^ 2 * (√h ^ 3 * c * I ^ 2) := by gcongr
    _ ≤ h ^ 2 * (2 * (N / h ^ 2) * q) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by field_simp

/-- **Coercivity of the exact flat cap kernel**, for bounded `u` supported in a ball. -/
theorem kernel_coercive (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) (hψ0 : ∀ l, 0 ≤ ψ l) (hc : 0 < c)
    (hsym : ∀ τ (ξ : E3), c / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ (convSym (capKer ψ τ) ξ).re)
    (T : ℝ) (hT0 : 0 < T) : ∃ κ : ℝ, 0 < κ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ u : E3 → ℝ,
      Measurable u → (∃ m, ∀ z, |u z| ≤ m) → (∀ z, T < ‖z‖ → u z = 0) → ∀ φ : E3 → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → κ * h ^ 4 * (∫ z, u z * φ z) ^ 2 ≤
        ((∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2) *
          ∫ z, ∫ v, u z * u (z + v) * wK ψ (‖v‖ / √h) (depthDiff h z v) := by
  obtain ⟨C, hC, htest⟩ := exists_test T hT0
  refine ⟨c / (2 * C * π), by positivity, fun h hh h1 u hu ⟨m, hm⟩ hT φ hφ hφc => ?_⟩
  obtain ⟨hi, hF⟩ := form_eq_integral_freq H he hψ hψ0 hh hu hm hT
  set J := ∫ z, ∫ v, u z * u (z + v) * wK ψ (‖v‖ / √h) (depthDiff h z v)
  set q := fun τ => (lineForm volume (capW ψ h τ) (fun v => v) (phased h τ u) (phased h τ u)).re
    with hq
  set N := (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2 with hN
  have hN0 : 0 ≤ N := add_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity)
  have hpos : ∀ τ, 0 ≤ q τ := fun τ =>
    (lineForm_coercive (integrable_capW H hh τ) (A := 1 + τ ^ 2)
      (by nlinarith [sq_nonneg τ]) (by positivity) (capW_symbol_lower hc.le hsym hh h1 τ)
      (memLp_phased h τ hu hm hT)).1
  have hone : ∀ τ ∈ Ioc (0 : ℝ) 1, c * h ^ 4 * (∫ z, u z * φ z) ^ 2 ≤ 2 * (C * N) * q τ := by
    intro τ hτ
    obtain ⟨Φ, hΦ, hΦN⟩ := htest h τ hh h1 hτ.1.le hτ.2 φ hφ hφc
    exact freq_estimate H hc.le hsym hh h1 hu hm hT hτ.1.le hτ.2 hΦ
      (hΦN.trans_eq (by ring))
  have hint : c * h ^ 4 * (∫ z, u z * φ z) ^ 2 ≤ 2 * (C * N) * ∫ τ in Ioc (0 : ℝ) 1, q τ := by
    rw [← integral_const_mul]
    calc _ = ∫ _τ in Ioc (0 : ℝ) 1, c * h ^ 4 * (∫ z, u z * φ z) ^ 2 := by simp
      _ ≤ _ := setIntegral_mono_on (integrableOn_const (by simp))
          (hi.integrableOn.const_mul _) measurableSet_Ioc hone
  have hall : ∫ τ in Ioc (0 : ℝ) 1, q τ ≤ π * J :=
    (setIntegral_le_integral hi (Eventually.of_forall hpos)).trans_eq hF
  have hfin := hint.trans (mul_le_mul_of_nonneg_left hall (by positivity))
  calc c / (2 * C * π) * h ^ 4 * (∫ z, u z * φ z) ^ 2
      = (c * h ^ 4 * (∫ z, u z * φ z) ^ 2) / (2 * C * π) := by ring
    _ ≤ (2 * (C * N) * (π * J)) / (2 * C * π) := div_le_div_of_nonneg_right hfin (by positivity)
    _ = _ := by field_simp

end Main

/-! ## The Euclidean cap form, up to the outer sphere -/

section Cap

open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D

variable {r₀ R r d η S h m : ℝ} {x₀ z w : E3} {F : E3 → ℝ} {ψ : ℝ → ℝ}

/-- `chordIntegral_euclid` for `F` that vanishes only strictly outside the ball of radius `R`. -/
theorem chordIntegral_euclid_of_lt (hR : 0 < R) (hz : ‖z‖ < R) (hw : ‖w‖ = 1)
    (hcl : ∀ t : ℝ, r₀ ≤ ‖z + t • w‖) (hFR : ∀ x : E3, R < ‖x‖ → F x = 0) :
    chordIntegral euclidG euclidDg r₀ R F z w = ∫ t : ℝ, F (z + t • w) := by
  set s := inner ℝ z w
  have hq0 : 0 ≤ s ^ 2 + R ^ 2 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  set q := √(s ^ 2 + R ^ 2 - ‖z‖ ^ 2)
  have hq2 : q ^ 2 = s ^ 2 + R ^ 2 - ‖z‖ ^ 2 := Real.sq_sqrt hq0
  have hq : 0 ≤ q := Real.sqrt_nonneg _
  have hsq : |s| < q := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by nlinarith [norm_nonneg z])
  have hsl := neg_abs_le s
  have hsr := le_abs_self s
  have key : ∀ t : ℝ, ‖z + t • w‖ ^ 2 = R ^ 2 + ((t + s) ^ 2 - q ^ 2) := fun t => by
    rw [norm_add_smul_sq _ hw, hq2]; ring
  have hnorm : ∀ t : ℝ, (t + s) ^ 2 = q ^ 2 → ‖z + t • w‖ = R := fun t ht => by
    have := key t; rw [ht, sub_self, add_zero] at this
    exact (pow_left_inj₀ (norm_nonneg _) hR.le two_ne_zero).1 this
  have hab : -s - q ≤ -s + q := by linarith
  have hin : ∀ t ∈ Icc (-s - q) (-s + q), z + t • w ∈ outerShell3D r₀ R := fun t ht => by
    refine ⟨hcl t, ?_⟩
    have h1 : (t + s) ^ 2 ≤ q ^ 2 := by nlinarith [ht.1, ht.2]
    have := key t
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR.le two_ne_zero).1 (by nlinarith)
  have hc := chordIntegral_eq (F := F) (K := 0) hR one_pos one_pos le_rfl le_rfl (by norm_num)
    (collarMetricBounds_euclid r₀ R) (derivLipschitz_euclid R) (shellGeodesicOn_line z hw hin)
    (by linarith) (by linarith) (hnorm _ (by ring)) (hnorm _ (by ring))
  simp only [zero_smul, add_zero] at hc
  rw [hc, intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => hFR _ ?_
  have h1 : q ^ 2 < (t + s) ^ 2 := by
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with h | h <;> nlinarith
  have := key t
  exact (pow_lt_pow_iff_left₀ hR.le (norm_nonneg _) two_ne_zero).1 (by nlinarith)

/-- `capForm_euclid` for caps that may touch the outer sphere (`r ≤ R`). -/
theorem capForm_euclid_of_le (hR : 0 < R) (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) {W : ℝ → E3 → Dir → ℝ}
    (hW : ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch euclidG z w) ^ 2 ≤ S ^ 2 * h)
    (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) :
    capForm euclidG euclidDg r₀ R x₀ d r η W h F =
      ∫ z, Real.exp (2 * capDepth x₀ d r η z / h) * F z *
        ∫ w : Dir, W h z w * (∫ t : ℝ, F (z + t • (w : E3))) ∂(volume : Measure E3).toSphere := by
  have hFR : ∀ x : E3, R < ‖x‖ → F x = 0 := fun x hx' => hF x fun hm => by linarith [hm.1]
  have hsph : ∀ᵐ z : E3, z ∉ Metric.sphere (0 : E3) R :=
    measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume 0 R)
  refine integral_congr_ae ?_
  filter_upwards [hsph] with z hzs
  by_cases hz : z ∈ lensCap x₀ d r η
  · have hzR : ‖z‖ < R := lt_of_le_of_ne (hz.1.trans hrR) fun hc => hzs (by simpa using hc)
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hw : ‖(w : E3)‖ = 1 := mem_sphere_zero_iff_norm.1 w.2
    by_cases h0 : W h z w = 0
    · simp [h0]
    · have hs := hW z hz w h0
      beta_reduce
      rw [launch_euclid z hw] at hs ⊢
      rw [chordIntegral_euclid_of_lt hR hzR hw (le_norm_add_smul hx hd hr₀ hρ hcl hz hw hs) hFR]
  · simp [hF z hz]

/-- `u = e^{D/h} F` as a function of `p = z + d x₀`. -/
def capU (x₀ : E3) (d c h : ℝ) (F : E3 → ℝ) (p : E3) : ℝ :=
  Real.exp ((‖p‖ ^ 2 - c ^ 2) / 2 / h) * F (p - d • x₀)

/-- **The cap form is the kernel form**, exactly, for the weight `capWeight ψ`. -/
theorem capForm_eq_kernel (hR : 0 < R) (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r₀) (hρ : 0 ≤ (1 + d) * r - η)
    (hcl : (r₀ + d * r) ^ 2 + S ^ 2 * h ≤ ((1 + d) * r - η) ^ 2) (hh : 0 < h)
    (hψ : Continuous ψ) (h0 : ∀ l, 0 ≤ ψ l) (h1 : ∀ l, ψ l ≤ 1) (hS : ∀ l, S ≤ |l| → ψ l = 0)
    (hF : ∀ z ∉ lensCap x₀ d r η, F z = 0) (hFm : Measurable F) (hm : ∀ z, |F z| ≤ m) :
    capForm euclidG euclidDg r₀ R x₀ d r η (fun h => capWeight ψ x₀ d h) h F =
      h⁻¹ * ∫ p, ∫ v, capU x₀ d ((1 + d) * r - η) h F p * capU x₀ d ((1 + d) * r - η) h F (p + v) *
        wK ψ (‖v‖ / √h) (depthDiff h p v) := by
  rw [capForm_euclid_of_le (W := fun h => capWeight ψ x₀ d h) hR hrR hx hd hr₀ hρ hcl
    (fun z _ w hw => capWeight_support hh hS hw) hF]
  simp only [capInner_eq hψ h0 h1 (fun z hz => hF z fun hc => absurd hc.1 (not_le.2 hz)) hFm hm]
  rw [← integral_sub_right_eq_self _ (d • x₀), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [sub_add_cancel, capDepth]
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only
  set c := (1 + d) * r - η
  have hk := capK_eq (ψ := ψ) (c := c) hh p (p + v)
  have hδ : chart h c (p + v) 2 - chart h c p 2 = depthDiff h p v := by
    rw [chart_two, chart_two, depthDiff]; field_simp; ring
  rw [add_sub_cancel_left, hδ] at hk
  have hx2 : p - d • x₀ + v = p + v - d • x₀ := by abel
  have hexp : Real.exp (2 * ((‖p‖ ^ 2 - c ^ 2) / 2) / h) * Real.exp (depthDiff h p v) =
      Real.exp ((‖p‖ ^ 2 - c ^ 2) / 2 / h) * Real.exp ((‖p + v‖ ^ 2 - c ^ 2) / 2 / h) := by
    rw [← Real.exp_add, ← Real.exp_add, depthDiff]; congr 1; field_simp; ring
  rw [hk, hx2, capU, capU]
  linear_combination (h⁻¹ * wK ψ (‖v‖ / √h) (depthDiff h p v) * F (p - d • x₀) *
    F (p + v - d • x₀)) * hexp

/-- **`LensCapCoercivity` for the Euclidean metric**, on every lens cap whose lower face lies above
the core: `r₀ < r - η`. -/
theorem lensCapCoercivity_euclid (hR : 0 < R) (hrR : r ≤ R) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hr₀ : 0 ≤ r₀) (hη : r₀ < r - η) : LensCapCoercivity euclidG euclidDg r₀ R x₀ d r η := by
  obtain ⟨S, c, ε, ψ, g₁, g₂, g₃, hS1, hc, hψ, he, hψb, hψ0, H, hsym⟩ := exists_cutoff_symbol
  have hr : 0 ≤ r := hx ▸ norm_nonneg _
  have hdr : 0 ≤ d * r := mul_nonneg hd hr
  have hρ : 0 ≤ (1 + d) * r - η := by nlinarith
  set gap := ((1 + d) * r - η) ^ 2 - (r₀ + d * r) ^ 2 with hgap
  have hgap0 : 0 < gap := sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero)
  obtain ⟨κ, hκ, hker⟩ := kernel_coercive H he hψ (fun l => (hψb l).1) hc hsym ((1 + d) * r + 1)
    (by nlinarith)
  refine ⟨2 * S, 1, min 1 (gap / (2 * S) ^ 2), κ, 3, fun h => capWeight ψ x₀ d h, by positivity, hκ,
    fun h z w => abs_gaussCut_le (fun l => (hψb l).1) (fun l => (hψb l).2) _,
    fun h hh z _ w hw => capWeight_support hh.1 hψ0 hw, fun h hh F hFm ⟨m, hm⟩ hF φ hφ hφc => ?_⟩
  have hh0 : 0 < h := hh.1
  have hh1 : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hcl : (r₀ + d * r) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + d) * r - η) ^ 2 := by
    have h2 := hh.2.le.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h2
    linarith
  rw [capForm_eq_kernel hR hrR hx hd hr₀ hρ hcl hh0 hψ (fun l => (hψb l).1) (fun l => (hψb l).2)
    hψ0 hF hFm hm]
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have huz : ∀ p, (1 + d) * r + 1 < ‖p‖ → capU x₀ d ((1 + d) * r - η) h F p = 0 := fun p hp => by
    rw [capU, hF _ fun hc => ?_, mul_zero]
    have h3 := norm_add_le (p - d • x₀) (d • x₀)
    rw [sub_add_cancel, norm_smul, Real.norm_of_nonneg hd, hx] at h3
    linarith [hc.1]
  have key := hker h hh0 hh1 (capU x₀ d ((1 + d) * r - η) h F)
    (by unfold capU; fun_prop)
    ⟨Real.exp ((((1 + d) * r + 1) ^ 2 - ((1 + d) * r - η) ^ 2) / 2 / h) * m, fun p => by
      by_cases hp : (1 + d) * r + 1 < ‖p‖
      · rw [huz p hp, abs_zero]; positivity
      · rw [capU, abs_mul, abs_of_pos (Real.exp_pos _)]
        have h4 := pow_le_pow_left₀ (norm_nonneg p) (not_lt.1 hp) 2
        gcongr
        exact hm _⟩ huz
    (fun p => φ (p - d • x₀)) (hφ.comp (contDiff_id.sub contDiff_const))
    (hφc.comp_homeomorph (Homeomorph.subRight (d • x₀)))
  have hd1 : ∀ p, fderiv ℝ (fun p => φ (p - d • x₀)) p = fderiv ℝ φ (p - d • x₀) :=
    fun p => fderiv_comp_sub _
  simp only [hd1, capU] at key
  rw [integral_sub_right_eq_self (fun p => φ p ^ 2) (d • x₀),
    integral_sub_right_eq_self (fun p => ‖fderiv ℝ φ p‖ ^ 2) (d • x₀)] at key
  have hI : ∫ p : E3, Real.exp ((‖p‖ ^ 2 - ((1 + d) * r - η) ^ 2) / 2 / h) * F (p - d • x₀) *
      φ (p - d • x₀) = ∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z := by
    rw [← integral_sub_right_eq_self
      (fun z => Real.exp (capDepth x₀ d r η z / h) * F z * φ z) (d • x₀)]
    simp only [sub_add_cancel, capDepth]
  rw [hI] at key
  have h5 := mul_le_mul_of_nonneg_left key (inv_nonneg.2 hh0.le)
  calc _ = h⁻¹ * (κ * h ^ 4 * (∫ z, Real.exp (capDepth x₀ d r η z / h) * F z * φ z) ^ 2) := by
        field_simp
    _ ≤ _ := h5
    _ = _ := by simp only [capU]; ring

/-- **The Euclidean shell X-ray transform is injective** on continuous functions, with no
hypothesis left: `LensCapCoercivity` at every point of the shell. -/
theorem shell_xray_injective_euclid (hr₀ : 0 < r₀) (hrR : r₀ < R) {f : E3 → ℝ}
    (hfc : ContinuousOn f (outerShell3D r₀ R)) (hI : ShellXRayVanishes euclidG euclidDg r₀ R f) :
    ∀ z ∈ outerShell3D r₀ R, f z = 0 :=
  shell_xray_injective_of_coercivity hr₀ hrR one_pos one_pos le_rfl (collarMetricBounds_euclid r₀ R)
    (fun x₀ h1 h2 => ⟨0, (‖x₀‖ - r₀) / 2, le_rfl, by linarith, by linarith, by norm_num,
      lensCapCoercivity_euclid (hr₀.trans hrR) h2 rfl le_rfl hr₀.le (by linarith)⟩) hfc hI

end Cap

end MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
