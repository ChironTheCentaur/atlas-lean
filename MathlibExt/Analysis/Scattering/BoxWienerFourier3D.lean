/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Box Fourier facts for the collar assembly (nonlinear rigidity W6g′ starters)

The freezing-error module `NormalTangentialFreeze3D` works on the Fourier side of one box and
takes three things as hypotheses that a concrete box supplies. This file proves them.

## Main results

* `fourier_mul_eq_conv`: `𝓕(φ u) = conv (𝓕φ) (𝓕u)` pointwise, for `φ` continuous with `φ` and
  `𝓕φ` integrable (a box cut-off or a cut-off coefficient) and `u` integrable (a box function:
  `L²` with bounded support). This is the identity that turns the true box equation into
  W6c-3's convolution form. Mathlib's convention `𝓕f(ν) = ∫ e^{-2πi⟪x,ν⟫} f(x) dx` gives it
  with no constant.
* `fourier_D0`: the same convention puts `D₀ = -i ∂₀` on the Fourier side as `dV`
  (multiplication by `aSym ν = 2πν₀`), the symbol `NormalTangentialFreeze3D` uses.
* `wienerW_ne_top`, `cM_sq_le` (**box Wiener bound**, Cauchy–Schwarz):
  `M(k)² ≤ W · ∫ ⟨z⟩₁⁶ |k|²`, `W = ∫_{ℝ³} ⟨z⟩₁⁻⁴ < ∞`.
* `cM_fourier_sq_le`: for a Schwartz `f`, `M(𝓕f)² ≤ 16 W (‖f‖²₂ + Σᵢ ‖∂ᵢ³ f‖²₂)` (Plancherel and
  `⟨z⟩₁⁶ ≤ 16 (1 + Σᵢ (2πzᵢ)⁶)`). So three pure derivatives per direction in `L²` bound the
  Wiener norm: this is the constant `C_χ` of the collar width (W6g′ handoff §4).
* `cM_fourier_ne_top`, `cM_dV_fourier_ne_top`: the cM-finiteness facts that
  `absorb_bound_D0'` takes as hypotheses hold for every Schwartz coefficient `f`
  (`k = 𝓕f`, `dV k = 𝓕(D₀ f)`).

* `absorb_unique`: the box equation of `NormalTangentialFreeze3D` has at most one solution in
  the weak space `‖ξ_F V‖₋₁ < ∞` (given `SmallCoeffs` and `M(k) < ∞`). With a solution in the
  strong space (contraction, owed) this gives `hfin1` without a density argument.
* Control: `cube_le_needs_16` (the `16` is sharp).

Not here: which box functions are used (W6g′ assembly), the explicit `x_c`-dependence of
`M(k_x)`, `M(k_T)` (paper, `br-nl/w6g/PAPER_W6G.md` §5), the a priori finiteness `hfin1`.
No mathematical novelty is claimed.
-/
@[expose] public noncomputable section

open Complex

namespace MathlibExt.Analysis.Scattering.BoxWienerFourier3D

open Real MeasureTheory FourierTransform
open scoped ENNReal FourierTransform SchwartzMap LineDeriv
open MathlibExt.Analysis.Scattering.FrozenHodgeGrad3D (E3 zetaSq zetaSq_pos)
open MathlibExt.Analysis.Scattering.NegSobMultiplier3D (conv aw aw_sq measurable_aw
  measurable_zetaSq lintegral_mul_sq_le)
open MathlibExt.Analysis.Scattering.NormalTangentialCoiso3D (aSym)
open MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D (cM dV)

/-! ## 1. `𝓕(φ u) = conv (𝓕φ) (𝓕u)` -/

/-- **Fourier transform of a product is the convolution of the transforms** (Mathlib's
convention, no constant). -/
theorem fourier_mul_eq_conv {φ u : E3 → ℂ} (hφ : Integrable φ) (hφc : Continuous φ)
    (hFφ : Integrable (𝓕 φ)) (hu : Integrable u) (ν : E3) :
    𝓕 (fun x => φ x * u x) ν = conv (𝓕 φ) (𝓕 u) ν := by
  have hinv : ∀ x, φ x = ∫ z, cexp (↑(2 * π * inner ℝ z x) * I) • 𝓕 φ z := fun x => by
    rw [← Real.fourierInv_eq', hφc.fourierInv_fourier_eq hφ hFφ]
  set G : E3 → E3 → ℂ := fun z x =>
    𝓕 φ z * (cexp (↑(-2 * π * inner ℝ x (ν - z)) * I) * u x) with hGdef
  have hcont : Continuous fun p : E3 × E3 => cexp (↑(-2 * π * inner ℝ p.2 (ν - p.1)) * I) := by
    fun_prop
  have hG : Integrable (Function.uncurry G) (volume.prod volume) := by
    refine (hFφ.mul_prod hu).mono ?_ (Filter.Eventually.of_forall fun p => le_of_eq ?_)
    · have h1 : AEStronglyMeasurable (fun p : E3 × E3 => 𝓕 φ p.1) (volume.prod volume) :=
        hFφ.1.comp_fst
      have h2 : AEStronglyMeasurable (fun p : E3 × E3 => u p.2) (volume.prod volume) :=
        hu.1.comp_snd
      exact h1.mul (hcont.aestronglyMeasurable.mul h2)
    · simp only [Function.uncurry, hGdef, norm_mul]
      rw [Complex.norm_exp_ofReal_mul_I, one_mul]
  have hphase : ∀ x z : E3, cexp (↑(-2 * π * inner ℝ x ν) * I) * cexp (↑(2 * π * inner ℝ z x) * I)
      = cexp (↑(-2 * π * inner ℝ x (ν - z)) * I) := fun x z => by
    rw [← Complex.exp_add, inner_sub_right, real_inner_comm z x]
    congr 1; push_cast; ring
  calc 𝓕 (fun x => φ x * u x) ν
      = ∫ x, cexp (↑(-2 * π * inner ℝ x ν) * I) • (φ x * u x) := Real.fourier_eq' _ _
    _ = ∫ x, ∫ z, G z x := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only [smul_eq_mul, hGdef]
      rw [hinv x, ← integral_mul_const, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [smul_eq_mul]
      rw [← hphase x z]; ring
    _ = ∫ z, ∫ x, G z x := (integral_integral_swap hG).symm
    _ = conv (𝓕 φ) (𝓕 u) ν := by
      simp only [conv, hGdef]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [Real.fourier_eq' u (ν - z), integral_const_mul]
      simp only [smul_eq_mul]

/-- The Schwartz case of `fourier_mul_eq_conv` (cut-offs and smooth coefficients). -/
theorem fourier_schwartz_mul_eq_conv (φ : 𝓢(E3, ℂ)) {u : E3 → ℂ} (hu : Integrable u)
    (ν : E3) : 𝓕 (fun x => φ x * u x) ν = conv (𝓕 ⇑φ) (𝓕 u) ν :=
  fourier_mul_eq_conv φ.integrable φ.continuous
    (by rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).integrable) hu ν

/-! ## 2. The convention for `D₀` -/

/-- The unit vector `e₀` (the normal box direction). -/
def e0 : E3 := EuclideanSpace.single 0 1

/-- `𝓕(∂_m f)(ν) = 2πi⟪ν, m⟫ 𝓕f(ν)`. -/
lemma fourier_lineDeriv_apply (f : 𝓢(E3, ℂ)) (m ν : E3) :
    𝓕 (⇑(∂_{m} f : 𝓢(E3, ℂ))) ν = (2 * π * I) * (inner ℝ ν m : ℂ) * 𝓕 (⇑f) ν := by
  have ht : (fun x : E3 => inner ℝ x m).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  have h := congrArg (fun g : 𝓢(E3, ℂ) => g ν) (SchwartzMap.fourier_lineDerivOp_eq f m)
  simp only [smul_apply, SchwartzMap.smulLeftCLM_apply_apply ht,
    SchwartzMap.fourier_coe] at h
  rw [h]; simp only [smul_eq_mul, Complex.real_smul]; ring

/-- `𝓕(D₀ f) = 2πν₀ · 𝓕f` with `D₀ = -i ∂₀`: Mathlib's `𝓕` turns `D₀` into `dV`. -/
theorem fourier_D0 (f : 𝓢(E3, ℂ)) (ν : E3) :
    𝓕 (fun x => -I * (∂_{e0} f : 𝓢(E3, ℂ)) x) ν = dV (𝓕 ⇑f) ν := by
  have hl : 𝓕 (fun x => -I * (∂_{e0} f : 𝓢(E3, ℂ)) x) ν =
      -I * 𝓕 (⇑(∂_{e0} f : 𝓢(E3, ℂ))) ν := by
    rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
    congr 1; ext x; simp only [Circle.smul_def, smul_eq_mul]; ring
  rw [hl, fourier_lineDeriv_apply]
  simp only [dV, aSym, e0, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  push_cast
  ring_nf; rw [I_sq]; ring

/-! ## 3. The box Wiener bound -/

/-- `W = ∫_{ℝ³} ⟨z⟩₁⁻⁴`, `⟨z⟩₁² = zetaSq 1 z = 1 + |2πz|²`. -/
def wienerW : ℝ≥0∞ := ∫⁻ z : E3, ENNReal.ofReal ((zetaSq 1 z)⁻¹ ^ 2)

lemma zetaSq_one_eq (z : E3) : zetaSq 1 z = 1 + (2 * π) ^ 2 * ‖z‖ ^ 2 := by
  rw [zetaSq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]; ring

lemma one_add_norm_sq_le (z : E3) : (1 + ‖z‖) ^ 2 ≤ 2 * zetaSq 1 z := by
  rw [zetaSq_one_eq]
  have h4 : (1 : ℝ) ≤ (2 * π) ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [sq_nonneg (1 - ‖z‖), norm_nonneg z, sq_nonneg ‖z‖]

/-- **The Wiener constant is finite** in dimension 3 (`4 > 3`). -/
theorem wienerW_ne_top : wienerW ≠ ∞ := by
  have hint : Integrable (fun z : E3 => 4 * (1 + ‖z‖) ^ (-(4 : ℝ))) :=
    (integrable_one_add_norm (E := E3) (by simp; norm_num)).const_mul 4
  refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have hz := zetaSq_pos one_pos z
  have hp : 0 < 1 + ‖z‖ := by positivity
  have h1 := one_add_norm_sq_le z
  rw [Real.rpow_neg hp.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hb : (1 + ‖z‖) ^ 4 ≤ 4 * zetaSq 1 z ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) h1 2
    nlinarith
  calc (zetaSq 1 z)⁻¹ ^ 2 = 1 / zetaSq 1 z ^ 2 := by rw [inv_pow, one_div]
    _ ≤ 4 / (1 + ‖z‖) ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    _ = 4 * ((1 + ‖z‖) ^ 4)⁻¹ := div_eq_mul_inv _ _

/-- **Box Wiener bound** (Cauchy–Schwarz): `M(k)² ≤ W ∫ ⟨z⟩₁⁶ |k|²`. -/
theorem cM_sq_le {k : E3 → ℂ} (hk : Measurable k) :
    cM k ^ 2 ≤ wienerW * ∫⁻ z, ENNReal.ofReal (zetaSq 1 z ^ 3) * ‖k z‖ₑ ^ 2 := by
  set a : E3 → ℝ≥0∞ := fun z => ENNReal.ofReal ((zetaSq 1 z)⁻¹ ^ 2)
  have ha0 : ∀ z, a z ≠ 0 := fun z => by
    have := zetaSq_pos one_pos z; simp only [a, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  have hma : Measurable a := ENNReal.measurable_ofReal.comp ((measurable_zetaSq 1).inv.pow_const 2)
  have h := lintegral_mul_sq_le (h := fun _ => 1) (G := fun z => ‖k z‖ₑ * aw (-1) z) (a := a)
    measurable_const (hk.eNorm.mul (measurable_aw _)) hma ha0 (fun _ => ENNReal.ofReal_ne_top)
  simp only [one_mul] at h
  refine (le_of_eq_of_le rfl h).trans_eq ?_
  congr 1
  refine lintegral_congr fun z => ?_
  have hz := zetaSq_pos one_pos z
  rw [mul_pow, sq (aw (-1) z), aw_sq]
  simp only [a, Int.natAbs_neg, Int.natAbs_one, pow_one]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity), inv_pow, inv_inv]
  rw [mul_comm (‖k z‖ₑ ^ 2), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  congr 2

/-! ## 4. Wiener norm of a Schwartz transform, and the cM-finiteness facts -/

/-- Unit vector `eᵢ`. -/
def ev (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The pure third derivative `∂ᵢ³ f`. -/
def d3 (i : Fin 3) (f : 𝓢(E3, ℂ)) : 𝓢(E3, ℂ) :=
  ∂_{ev i} (∂_{ev i} (∂_{ev i} f : 𝓢(E3, ℂ)) : 𝓢(E3, ℂ))

lemma norm_fourier_d3 (i : Fin 3) (f : 𝓢(E3, ℂ)) (ν : E3) :
    ‖𝓕 (⇑(d3 i f)) ν‖ = |2 * π * ν i| ^ 3 * ‖𝓕 (⇑f) ν‖ := by
  rw [d3, fourier_lineDeriv_apply, fourier_lineDeriv_apply, fourier_lineDeriv_apply]
  simp only [ev, EuclideanSpace.inner_single_right, conj_trivial, one_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.pi_pos, abs_two]
  ring

lemma lintegral_sq_fourier (g : 𝓢(E3, ℂ)) :
    ∫⁻ ν, ‖𝓕 (⇑g) ν‖ₑ ^ 2 = ∫⁻ x, ‖g x‖ₑ ^ 2 := by
  have hint : ∀ h : 𝓢(E3, ℂ), Integrable fun x => ‖h x‖ ^ 2 := fun h =>
    (h.memLp 2).integrable_norm_pow (by norm_num)
  have e1 := ofReal_integral_eq_lintegral_ofReal (hint (𝓕 g))
    (Filter.Eventually.of_forall fun _ => by positivity)
  have e2 := ofReal_integral_eq_lintegral_ofReal (hint g)
    (Filter.Eventually.of_forall fun _ => by positivity)
  have hP := SchwartzMap.integral_norm_sq_fourier g
  simp only [SchwartzMap.fourier_coe] at e1 hP
  simp_rw [MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.enorm_sq_eq]
  rw [← e1, ← e2, hP]

lemma lintegral_sq_ne_top (g : 𝓢(E3, ℂ)) : ∫⁻ x, ‖g x‖ₑ ^ 2 ≠ ∞ := by
  have h := ((g.memLp 2).integrable_norm_pow (by norm_num : (2 : ℕ) ≠ 0)).lintegral_lt_top
  simp_rw [MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.enorm_sq_eq]
  exact h.ne

lemma cube_le (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (1 + a + b + c) ^ 3 ≤ 16 * (1 + a ^ 3 + b ^ 3 + c ^ 3) := by
  have two : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := fun x y hx hy => by
    nlinarith [mul_nonneg hx hy, sq_nonneg (x - y),
      mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
  have h1 := two (1 + a) (b + c) (by linarith) (by linarith)
  have h2 := two 1 a zero_le_one ha
  have h3 := two b c hb hc
  calc (1 + a + b + c) ^ 3 = ((1 + a) + (b + c)) ^ 3 := by ring
    _ ≤ 4 * ((1 + a) ^ 3 + (b + c) ^ 3) := h1
    _ ≤ 4 * (4 * (1 ^ 3 + a ^ 3) + 4 * (b ^ 3 + c ^ 3)) := by gcongr
    _ = 16 * (1 + a ^ 3 + b ^ 3 + c ^ 3) := by ring

/-- Control: the constant `16` in `cube_le` is sharp (`a = b = c = 1`: `64 = 16 · 4`). -/
theorem cube_le_needs_16 : ¬ ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
    (1 + a + b + c) ^ 3 ≤ 15 * (1 + a ^ 3 + b ^ 3 + c ^ 3) := by
  intro h; have := h 1 1 1 zero_le_one zero_le_one zero_le_one; norm_num at this

/-- **Wiener norm of a Schwartz transform**: `M(𝓕f)² ≤ 16 W (‖f‖²₂ + Σᵢ ‖∂ᵢ³f‖²₂)`. -/
theorem cM_fourier_sq_le (f : 𝓢(E3, ℂ)) :
    cM (𝓕 ⇑f) ^ 2 ≤ 16 * wienerW * ((∫⁻ x, ‖f x‖ₑ ^ 2) + (∫⁻ x, ‖d3 0 f x‖ₑ ^ 2) +
      (∫⁻ x, ‖d3 1 f x‖ₑ ^ 2) + ∫⁻ x, ‖d3 2 f x‖ₑ ^ 2) := by
  have hm : Measurable (𝓕 ⇑f) := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 f).continuous.measurable
  suffices key : ∫⁻ z, ENNReal.ofReal (zetaSq 1 z ^ 3) * ‖𝓕 (⇑f) z‖ₑ ^ 2 ≤
      16 * ((∫⁻ x, ‖f x‖ₑ ^ 2) + (∫⁻ x, ‖d3 0 f x‖ₑ ^ 2) +
      (∫⁻ x, ‖d3 1 f x‖ₑ ^ 2) + ∫⁻ x, ‖d3 2 f x‖ₑ ^ 2) by
    calc cM (𝓕 ⇑f) ^ 2 ≤ _ := cM_sq_le hm
      _ ≤ wienerW * (16 * ((∫⁻ x, ‖f x‖ₑ ^ 2) + (∫⁻ x, ‖d3 0 f x‖ₑ ^ 2) +
      (∫⁻ x, ‖d3 1 f x‖ₑ ^ 2) + ∫⁻ x, ‖d3 2 f x‖ₑ ^ 2)) := by gcongr
      _ = _ := by ring
  rw [← lintegral_sq_fourier f, ← lintegral_sq_fourier (d3 0 f), ← lintegral_sq_fourier (d3 1 f),
    ← lintegral_sq_fourier (d3 2 f)]
  have hme : ∀ g : 𝓢(E3, ℂ), Measurable fun ν => ‖𝓕 (⇑g) ν‖ₑ ^ 2 := fun g => by
    rw [← SchwartzMap.fourier_coe]; exact ((𝓕 g).continuous.measurable.eNorm.pow_const 2)
  calc ∫⁻ z, ENNReal.ofReal (zetaSq 1 z ^ 3) * ‖𝓕 (⇑f) z‖ₑ ^ 2
      ≤ ∫⁻ ν, 16 * (‖𝓕 (⇑f) ν‖ₑ ^ 2 + ‖𝓕 (⇑(d3 0 f)) ν‖ₑ ^ 2 + ‖𝓕 (⇑(d3 1 f)) ν‖ₑ ^ 2 +
          ‖𝓕 (⇑(d3 2 f)) ν‖ₑ ^ 2) := lintegral_mono fun ν => ?_
    _ = _ := by
      have h1 := lintegral_add_right (μ := volume) (fun ν => ‖𝓕 (⇑f) ν‖ₑ ^ 2 +
        ‖𝓕 (⇑(d3 0 f)) ν‖ₑ ^ 2 + ‖𝓕 (⇑(d3 1 f)) ν‖ₑ ^ 2) (hme (d3 2 f))
      have h2 := lintegral_add_right (μ := volume) (fun ν => ‖𝓕 (⇑f) ν‖ₑ ^ 2 +
        ‖𝓕 (⇑(d3 0 f)) ν‖ₑ ^ 2) (hme (d3 1 f))
      have h3 := lintegral_add_right (μ := volume) (fun ν => ‖𝓕 (⇑f) ν‖ₑ ^ 2) (hme (d3 0 f))
      beta_reduce at h1 h2 h3
      rw [lintegral_const_mul' _ _ (by simp), h1, h2, h3]
  simp only [MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.enorm_sq_eq,
    norm_fourier_d3]
  rw [← ENNReal.ofReal_mul (by have := zetaSq_pos one_pos ν; positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat 16, ← ENNReal.ofReal_mul (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hc := cube_le ((2 * π * ν 0) ^ 2) ((2 * π * ν 1) ^ 2) ((2 * π * ν 2) ^ 2)
    (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
  have hz : zetaSq 1 ν = 1 + (2 * π * ν 0) ^ 2 + (2 * π * ν 1) ^ 2 + (2 * π * ν 2) ^ 2 := by
    rw [zetaSq]; ring
  have hk := sq_nonneg ‖𝓕 (⇑f) ν‖
  simp only [mul_pow, ← pow_mul, show ∀ x : ℝ, |x| ^ 6 = (x ^ 2) ^ 3 from fun x => by
    rw [← sq_abs x, ← pow_mul]] at *
  rw [hz]
  nlinarith [mul_le_mul_of_nonneg_right hc hk]

/-- **cM-finiteness for a Schwartz coefficient**: `M(𝓕f) < ∞`. -/
theorem cM_fourier_ne_top (f : 𝓢(E3, ℂ)) : cM (𝓕 ⇑f) ≠ ∞ := by
  have h := cM_fourier_sq_le f
  have hr : 16 * wienerW * ((∫⁻ x, ‖f x‖ₑ ^ 2) + (∫⁻ x, ‖d3 0 f x‖ₑ ^ 2) +
      (∫⁻ x, ‖d3 1 f x‖ₑ ^ 2) + ∫⁻ x, ‖d3 2 f x‖ₑ ^ 2) ≠ ∞ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) wienerW_ne_top) ?_
    simp only [ne_eq, ENNReal.add_eq_top, lintegral_sq_ne_top, or_self, not_false_eq_true]
  have h2 : cM (𝓕 ⇑f) ^ 2 ≠ ∞ := ne_top_of_le_ne_top hr h
  exact fun ht => h2 (by rw [ht]; simp)

/-- `dV (𝓕f) = 𝓕(D₀f)` with `D₀f = -i ∂₀ f` Schwartz, as a Schwartz map. -/
lemma dV_fourier_eq (f : 𝓢(E3, ℂ)) :
    dV (𝓕 ⇑f) = 𝓕 ⇑((-I) • ∂_{e0} f) := by
  funext ν
  rw [← fourier_D0 f ν]; rfl

/-- **cM-finiteness at the `D₀` level**: `M(dV (𝓕f)) < ∞`. -/
theorem cM_dV_fourier_ne_top (f : 𝓢(E3, ℂ)) : cM (dV (𝓕 ⇑f)) ≠ ∞ := by
  rw [dV_fourier_eq]; exact cM_fourier_ne_top _

/-! ## 5. Uniqueness in the weak space (first half of the `hfin1` route) -/

open MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D (nrm xiV SmallCoeffs absorb_bound
  integrable_conv_ae nrm_F_le measurable_xiV)
open MathlibExt.Analysis.Scattering.NormalGaugeSpaces3D (symXiF sobWt sobWt_pos)

lemma measurable_sobWt' (F : ℝ) : Measurable fun ν => ENNReal.ofReal (sobWt F (-1) ν) :=
  ENNReal.measurable_ofReal.comp
    (MathlibExt.Analysis.Scattering.NegSobMultiplier3D.measurable_sobWt F (-1))

lemma nrm_ne_top_of_xiV {F : ℝ} (hF : 1 ≤ F) {V : E3 → ℂ} (h : nrm F (-1) (xiV F V) ≠ ∞) :
    nrm F (-1) V ≠ ∞ := by
  have h1F : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (F ^ 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by nlinarith)
  refine ne_top_of_le_ne_top h ?_
  calc nrm F (-1) V = 1 * nrm F (-1) V := (one_mul _).symm
    _ ≤ ENNReal.ofReal (F ^ 2) * nrm F (-1) V := by gcongr
    _ ≤ _ := nrm_F_le F V

/-- **Uniqueness of the box equation in the weak space** `‖ξ_F V‖₋₁ < ∞`: two solutions with
the same right side agree a.e. So a solution found in the strong space (`‖ξ_F D₀V‖₋₁ < ∞` too,
by a contraction there) IS the true `V`, which gives `hfin1` without density
(`br-nl/w6g/PAPER_W6G.md` §4). -/
theorem absorb_unique {F : ℝ} (hF : 1 ≤ F) {β : ℂ} (hβ : ‖β‖ ≤ F / 4) {kT kx V W R : E3 → ℂ}
    (hkT : Measurable kT) (hkx : Measurable kx) (hV : Measurable V) (hW : Measurable W)
    (hS : SmallCoeffs F kT kx) (hMT : cM kT ≠ ∞) (hMx : cM kx ≠ ∞)
    (hfV : nrm F (-1) (xiV F V) ≠ ∞) (hfW : nrm F (-1) (xiV F W) ≠ ∞)
    (heqV : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * V ν =
      R ν - conv kT V ν - (1 / 2 : ℂ) * conv kx (xiV F V) ν)
    (heqW : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * W ν =
      R ν - conv kT W ν - (1 / 2 : ℂ) * conv kx (xiV F W) ν) :
    V =ᵐ[volume] W := by
  have hF0 : 0 < F := by linarith
  set D : E3 → ℂ := fun ν => V ν - W ν with hD
  have hDm : Measurable D := hV.sub hW
  have hxi : xiV F D = fun ν => xiV F V ν - xiV F W ν := by
    funext ν; simp only [xiV, hD, mul_sub]
  have hfD : nrm F (-1) (xiV F D) ≠ ∞ := by
    have hle : nrm F (-1) (xiV F D) ≤ 2 * nrm F (-1) (xiV F V) + 2 * nrm F (-1) (xiV F W) := by
      rw [hxi]; unfold nrm
      have mV : Measurable fun ν => ENNReal.ofReal (sobWt F (-1) ν) * ‖xiV F V ν‖ₑ ^ 2 :=
        (measurable_sobWt' F).mul ((measurable_xiV F hV).eNorm.pow_const 2)
      have mW : Measurable fun ν => ENNReal.ofReal (sobWt F (-1) ν) * ‖xiV F W ν‖ₑ ^ 2 :=
        (measurable_sobWt' F).mul ((measurable_xiV F hW).eNorm.pow_const 2)
      have eA := lintegral_add_left (μ := volume) (mV.const_mul 2)
        (fun ν => 2 * (ENNReal.ofReal (sobWt F (-1) ν) * ‖xiV F W ν‖ₑ ^ 2))
      have eV := lintegral_const_mul (μ := volume) 2 mV
      have eW := lintegral_const_mul (μ := volume) 2 mW
      beta_reduce at eA eV eW
      rw [← eV, ← eW, ← eA]
      refine lintegral_mono fun ν => ?_
      have h2 : ‖xiV F V ν - xiV F W ν‖ₑ ^ 2 ≤ 2 * ‖xiV F V ν‖ₑ ^ 2 + 2 * ‖xiV F W ν‖ₑ ^ 2 := by
        simp only [MathlibExt.Analysis.Scattering.NormalTangentialFreeze3D.enorm_sq_eq]
        rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := norm_sub_le (xiV F V ν) (xiV F W ν)
        nlinarith [norm_nonneg (xiV F V ν - xiV F W ν), norm_nonneg (xiV F V ν),
          norm_nonneg (xiV F W ν), sq_nonneg (‖xiV F V ν‖ - ‖xiV F W ν‖)]
      calc _ ≤ ENNReal.ofReal (sobWt F (-1) ν) * (2 * ‖xiV F V ν‖ₑ ^ 2 + 2 * ‖xiV F W ν‖ₑ ^ 2) := by
            gcongr
        _ = _ := by ring
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) hfV,
      ENNReal.mul_ne_top (by simp) hfW⟩) hle
  have iV := integrable_conv_ae hF hkT hV hMT (nrm_ne_top_of_xiV hF hfV)
  have iW := integrable_conv_ae hF hkT hW hMT (nrm_ne_top_of_xiV hF hfW)
  have jV := integrable_conv_ae hF hkx (measurable_xiV F hV) hMx hfV
  have jW := integrable_conv_ae hF hkx (measurable_xiV F hW) hMx hfW
  have heqD : ∀ᵐ ν, ((1 / 2 : ℂ) * symXiF F ν + β) * D ν =
      (0 : E3 → ℂ) ν - conv kT D ν - (1 / 2 : ℂ) * conv kx (xiV F D) ν := by
    filter_upwards [heqV, heqW, iV, iW, jV, jW] with ν eV eW a b c d
    have c1 : conv kT D ν = conv kT V ν - conv kT W ν := by
      simp only [conv, hD, mul_sub]; exact integral_sub a b
    have c2 : conv kx (xiV F D) ν = conv kx (xiV F V) ν - conv kx (xiV F W) ν := by
      rw [hxi]; simp only [conv, mul_sub]; exact integral_sub c d
    rw [c1, c2]; simp only [hD, mul_sub, Pi.zero_apply]; rw [eV, eW]; ring
  have hb := absorb_bound (R := 0) hF hβ hkT hkx hDm measurable_zero hS hfD heqD
  replace hb : nrm F (-1) (xiV F D) ≤ 0 := hb.trans (by simp [nrm])
  rw [nonpos_iff_eq_zero] at hb
  unfold nrm at hb
  have hz := (lintegral_eq_zero_iff (f := fun ν => ENNReal.ofReal (sobWt F (-1) ν) *
    ‖xiV F D ν‖ₑ ^ 2) ((measurable_sobWt' F).mul
    ((measurable_xiV F hDm).eNorm.pow_const 2))).1 hb
  filter_upwards [hz] with ν hν
  simp only [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero, pow_eq_zero_iff,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, eNorm_eq_zero] at hν
  rcases hν with h | h
  · exact absurd h (not_le.2 (sobWt_pos hF0 _ ν))
  · have hs : symXiF F ν ≠ 0 := by
      intro h0; have := congrArg Complex.im h0
      simp [symXiF] at this; linarith
    simp only [xiV, hD, mul_eq_zero, hs, false_or] at h
    exact sub_eq_zero.1 h

end MathlibExt.Analysis.Scattering.BoxWienerFourier3D
