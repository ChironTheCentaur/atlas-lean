/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.FixedLambdaHalfSobolevRemainderBound3D

/-!
# The half-Sobolev absorption lemma on `L²(ℝ³)`, via truncated multipliers (BR-11b-3, first piece)

#1537 proved an abstract absorption lemma, `norm_inner_le_halfNorm`: on an inner product space,
with `P` symmetric, `Q = P⁻¹` bounded and `‖P P R u‖ ≤ ε ‖u‖`, a symmetric `R` satisfies
`|⟨R f, f⟩| ≤ ε ‖Q f‖²`. It needs a common domain on which `P = Λ^{1/2}` is defined and invertible;
`H^∞` is not one. This file realizes it on `L²(ℝ³)` itself, with truncated Fourier multipliers.

* `mulOp`, `fmul`: multiplication by a bounded measurable real `m`, and the Fourier multiplier
  `𝓕⁻¹ m 𝓕`, as linear maps on `L²(ℝ³)` (`Lp.fourierTransformₗᵢ`); `inner_fmul` (symmetric),
  `fmul_fmul`, `fmul_fmul_eq_self` (composition), `norm_fmul_sq`, `norm_fmul_le`;
* `norm_inner_le_trunc`: for a measurable weight `w ≥ a > 0` and `Λ_N = 𝓕⁻¹ min(w, N) 𝓕`
  (`P = Λ_N^{1/2}`, `Q = Λ_N^{-1/2}`, both bounded), if `R` is symmetric and
  `‖Λ_N R u‖ ≤ ε ‖u‖` then `|⟨R f, f⟩| ≤ ε ∫ |𝓕 f|² / min(w, N)`;
* `norm_inner_le_halfSobolev` (headline): if this holds for every `N ≥ a`, then
  `|⟨R f, f⟩| ≤ ε ∫ |𝓕 f|² / w` (dominated convergence as `N → ∞`);
* `trunc_bound_of_weighted`: the natural hypothesis `∫ w² |𝓕(R u)|² ≤ (ε ‖u‖)²`
  (`R : L² → H¹_w` with norm `ε`) gives all the truncated bounds;
* `norm_inner_le_halfSobolev_schwartz`: with the frozen models' weight `w = √(λ + π²|ξ|²)`
  (#1531, #1535) and Schwartz `f`, the bound reads `|⟨R f, f⟩| ≤ ε ∫ |𝓕 f|² / √(λ + π²|ξ|²)`, the
  norm in which #1535's frozen operator is coercive.

## Scope

First piece of BR-11b-3 only. NOT done: realizing the remainder of BR-11b as such an `R` on `L²`
(#1539 is a bound on a ball for a kernel class and #1542 covers finite factorised sums of
Schwartz inputs; both are weak-form bounds that still have to be extended to `L²` and turned into
`∫ w² |𝓕(R u)|² ≤ (ε‖u‖)²`); extending #1535's coercivity from Schwartz functions to `L²`; the
pairing `(∫ u φ)² ≤ ‖u‖²_{H^{-1/2}} ‖φ‖²_{H¹}` and the wiring into #1541's `LensCapCoercivity`.
Even all of these would give a conditional statement: the curved-minus-frozen identification
(B-4 / BR-9b-2b), the comparison of the front-face models with the cap in scattering
variables (#1538, #1541) and the secant-slope versus launch-slope comparison (#1541 follow-up,
#1545) are missing. Note also that a symmetric `R` defined on all of `L²` is automatically
bounded (Hellinger-Toeplitz), so the remainder must first be shown to be `L²`-bounded before it
can be used here. Mathematics classical (Plancherel, Fourier multipliers);
first formalization here.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D
open MathlibExt.Analysis.Scattering
open MeasureTheory Real
open scoped ComplexInnerProductSpace FourierTransform

/-- `L²(ℝ³; ℂ)`. -/
local notation "L2" => Lp (α := E3) ℂ 2

variable {m : E3 → ℝ} {M : ℝ}

theorem memLp_mul (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    MemLp (fun ξ => (m ξ : ℂ) * f ξ) 2 :=
  MemLp.of_le_mul (Lp.memLp f)
    ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun ξ => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))

/-- Multiplication by a bounded measurable real function, as a linear map on `L²(ℝ³)`. -/
noncomputable def mulOp (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) : L2 →ₗ[ℂ] L2 where
  toFun f := (memLp_mul hm hb f).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul hm hb (f + g)).coeFn_toLp, (memLp_mul hm hb f).coeFn_toLp,
      (memLp_mul hm hb g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mul hm hb f).toLp _) ((memLp_mul hm hb g).toLp _)] with ξ h1 h2 h3 h4 h5
    rw [h5, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul hm hb (c • f)).coeFn_toLp, (memLp_mul hm hb f).coeFn_toLp,
      Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_mul hm hb f).toLp _)] with ξ h1 h2 h3 h4
    rw [RingHom.id_apply, h4, h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

theorem mulOp_ae (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    (mulOp hm hb f : E3 → ℂ) =ᵐ[volume] fun ξ => (m ξ : ℂ) * f ξ :=
  (memLp_mul hm hb f).coeFn_toLp

theorem inner_mulOp (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f g : L2) :
    ⟪mulOp hm hb f, g⟫ = ⟪f, mulOp hm hb g⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae hm hb f, mulOp_ae hm hb g] with ξ h1 h2
  rw [h1, h2]
  simp only [inner, star_mul', Complex.star_def, Complex.conj_ofReal]
  ring

theorem mulOp_mulOp {m' : E3 → ℝ} {M' : ℝ} (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hm' : Measurable m') (hb' : ∀ ξ, |m' ξ| ≤ M') (h1 : ∀ ξ, m ξ * m' ξ = 1) (f : L2) :
    mulOp hm hb (mulOp hm' hb' f) = f := by
  refine Lp.ext ?_
  filter_upwards [mulOp_ae hm hb (mulOp hm' hb' f), mulOp_ae hm' hb' f] with ξ e1 e2
  rw [e1, e2, ← mul_assoc, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_mul]

theorem norm_sq_L2 (f : L2) : ‖f‖ ^ 2 = ∫ ξ, ‖f ξ‖ ^ 2 := by
  have e : ⟪f, f⟫ = ((∫ ξ, ‖f ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
    congr 1; funext ξ; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (f ξ)]; push_cast; rfl
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), e]; exact RCLike.ofReal_re _

theorem norm_mulOp_sq (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    ‖mulOp hm hb f‖ ^ 2 = ∫ ξ, m ξ ^ 2 * ‖f ξ‖ ^ 2 := by
  rw [norm_sq_L2]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae hm hb f] with ξ h1
  rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

/-- The Fourier transform on `L²(ℝ³)`. -/
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 ℂ

/-- The Fourier multiplier `𝓕⁻¹ m 𝓕` on `L²(ℝ³)`, for bounded measurable real `m`. -/
noncomputable def fmul (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) : L2 →ₗ[ℂ] L2 :=
  (𝓕₂).symm.toLinearEquiv.toLinearMap ∘ₗ mulOp hm hb ∘ₗ (𝓕₂).toLinearEquiv.toLinearMap

theorem fmul_apply (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    fmul hm hb f = (𝓕₂).symm (mulOp hm hb (𝓕₂ f)) := rfl

theorem inner_fmul (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f g : L2) :
    ⟪fmul hm hb f, g⟫ = ⟪f, fmul hm hb g⟫ := by
  rw [fmul_apply, fmul_apply, ← (𝓕₂).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    inner_mulOp, ← (𝓕₂).inner_map_map f, LinearIsometryEquiv.apply_symm_apply]

theorem fmul_fmul {m' : E3 → ℝ} {M' : ℝ} (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hm' : Measurable m') (hb' : ∀ ξ, |m' ξ| ≤ M') (f : L2) {m'' : E3 → ℝ} {M'' : ℝ}
    (hm'' : Measurable m'') (hb'' : ∀ ξ, |m'' ξ| ≤ M'') (h : ∀ ξ, m ξ * m' ξ = m'' ξ) :
    fmul hm hb (fmul hm' hb' f) = fmul hm'' hb'' f := by
  rw [fmul_apply, fmul_apply, fmul_apply, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  refine Lp.ext ?_
  filter_upwards [mulOp_ae hm hb (mulOp hm' hb' (𝓕₂ f)), mulOp_ae hm' hb' (𝓕₂ f),
    mulOp_ae hm'' hb'' (𝓕₂ f)] with ξ e1 e2 e3
  rw [e1, e2, e3, ← mul_assoc, ← Complex.ofReal_mul, h]

theorem norm_fmul_sq (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    ‖fmul hm hb f‖ ^ 2 = ∫ ξ, m ξ ^ 2 * ‖(𝓕₂ f : L2) ξ‖ ^ 2 := by
  rw [fmul_apply, LinearIsometryEquiv.norm_map, norm_mulOp_sq]

/-- The quadratic form of a Fourier multiplier: `⟨𝓕⁻¹ m 𝓕 f, f⟩ = ∫ m |𝓕 f|²`. -/
theorem inner_fmul_self (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    ⟪fmul hm hb f, f⟫ = ((∫ ξ, m ξ * ‖(𝓕₂ f : L2) ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [fmul_apply, ← (𝓕₂).inner_map_map, LinearIsometryEquiv.apply_symm_apply,
    MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae hm hb (𝓕₂ f)] with ξ h1
  rw [h1]
  simp only [inner, star_mul', Complex.star_def, Complex.conj_ofReal]
  have key := Complex.mul_conj' ((𝓕₂ f : L2) ξ)
  push_cast
  linear_combination (m ξ : ℂ) * key

theorem fmul_fmul_eq_self {m' : E3 → ℝ} {M' : ℝ} (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hm' : Measurable m') (hb' : ∀ ξ, |m' ξ| ≤ M') (h1 : ∀ ξ, m ξ * m' ξ = 1) (f : L2) :
    fmul hm hb (fmul hm' hb' f) = f := by
  rw [fmul_apply, fmul_apply, LinearIsometryEquiv.apply_symm_apply, mulOp_mulOp hm hb hm' hb' h1,
    LinearIsometryEquiv.symm_apply_apply]

theorem integrable_norm_sq_L2 (f : L2) : Integrable fun ξ => ‖f ξ‖ ^ 2 :=
  (Lp.memLp f).integrable_norm_pow two_ne_zero

theorem norm_fmul_le (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    ‖fmul hm hb f‖ ≤ M * ‖f‖ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  refine le_of_sq_le_sq ?_ (by positivity) |>.trans_eq' rfl
  rw [norm_fmul_sq, mul_pow, ← LinearIsometryEquiv.norm_map 𝓕₂ f, norm_sq_L2 (𝓕₂ f),
    ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((integrable_norm_sq_L2 _).const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  have : m ξ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ξ) 2
  exact mul_le_mul_of_nonneg_right this (by positivity)

variable {w : E3 → ℝ} {a N : ℝ}

theorem trunc_pos (hwa : ∀ ξ, a ≤ w ξ) (haN : a ≤ N) (ξ : E3) : a ≤ min (w ξ) N :=
  le_min (hwa ξ) haN

theorem abs_trunc_le (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ) (haN : a ≤ N) (ξ : E3) :
    |min (w ξ) N| ≤ N := by
  rw [abs_of_pos (ha.trans_le (trunc_pos hwa haN ξ))]; exact min_le_right _ _

theorem abs_sqrt_trunc_le (ξ : E3) : |√(min (w ξ) N)| ≤ √N := by
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (min_le_right _ _)

theorem abs_inv_sqrt_trunc_le (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ) (haN : a ≤ N) (ξ : E3) :
    |(√(min (w ξ) N))⁻¹| ≤ (√a)⁻¹ := by
  rw [abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  exact inv_anti₀ (Real.sqrt_pos.2 ha) (Real.sqrt_le_sqrt (trunc_pos hwa haN ξ))

theorem measurable_trunc (hw : Measurable w) : Measurable fun ξ => min (w ξ) N :=
  hw.min measurable_const

/-- **#1537's half-norm lemma, realized on `L²(ℝ³)` at truncation `N`.** Let `w ≥ a > 0` be a
measurable weight, `Λ_N = 𝓕⁻¹ min(w, N) 𝓕`. If `R` is symmetric and `‖Λ_N R u‖ ≤ ε ‖u‖`, then
`|⟨R f, f⟩| ≤ ε ∫ |𝓕 f|² / min(w, N)`. -/
theorem norm_inner_le_trunc (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ) (haN : a ≤ N)
    (R : L2 →ₗ[ℂ] L2) (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hRN : ∀ u, ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R u)‖ ≤ ε * ‖u‖)
    (f : L2) :
    ‖⟪R f, f⟫‖ ≤ ε * ∫ ξ, ‖(𝓕₂ f : L2) ξ‖ ^ 2 / min (w ξ) N := by
  have hs : Measurable fun ξ => √(min (w ξ) N) := (measurable_trunc hw).sqrt
  have hi : Measurable fun ξ => (√(min (w ξ) N))⁻¹ := hs.inv
  set P := fmul hs (abs_sqrt_trunc_le (w := w) (N := N))
  set Q := fmul hi (abs_inv_sqrt_trunc_le ha hwa haN)
  have hpos : ∀ ξ, 0 < √(min (w ξ) N) := fun ξ =>
    Real.sqrt_pos.2 (ha.trans_le (trunc_pos hwa haN ξ))
  have hPQ : ∀ u, P (Q u) = u := fun u =>
    fmul_fmul_eq_self _ _ _ _ (fun ξ => mul_inv_cancel₀ (hpos ξ).ne') u
  have hQP : ∀ u, Q (P u) = u := fun u =>
    fmul_fmul_eq_self _ _ _ _ (fun ξ => inv_mul_cancel₀ (hpos ξ).ne') u
  have hPP : ∀ u, P (P u) = fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) u := fun u =>
    fmul_fmul _ _ _ _ u _ _ (fun ξ => Real.mul_self_sqrt (ha.le.trans (trunc_pos hwa haN ξ)))
  have key := FixedLambdaHalfSobolevRemainderBound3D.norm_inner_le_halfNorm R P Q hR
    (inner_fmul _ _) hPQ hQP (inv_nonneg.2 (Real.sqrt_nonneg a)) (norm_fmul_le _ _) hε
    (fun u => (hPP (R u)).symm ▸ hRN u) f
  refine key.trans_eq ?_
  rw [norm_fmul_sq]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [inv_pow, Real.sq_sqrt (ha.le.trans (trunc_pos hwa haN ξ))]
  field_simp

theorem tendsto_integral_trunc (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ)
    {g : E3 → ℝ} (hg : Integrable g) (hg0 : ∀ ξ, 0 ≤ g ξ) :
    Filter.Tendsto (fun n : ℕ => ∫ ξ, g ξ / min (w ξ) (a + n)) Filter.atTop
      (nhds (∫ ξ, g ξ / w ξ)) := by
  have hF : ∀ n : ℕ, AEStronglyMeasurable (fun ξ => g ξ / min (w ξ) (a + n)) volume := fun n =>
    (hg.aemeasurable.div (measurable_trunc (N := a + n) hw).aemeasurable).aestronglyMeasurable
  refine tendsto_integral_of_dominated_convergence (fun ξ => g ξ / a) hF (hg.div_const a)
    (fun n => Filter.Eventually.of_forall fun ξ => ?_) (Filter.Eventually.of_forall fun ξ => ?_)
  · have h1 : a ≤ min (w ξ) (a + n) := le_min (hwa ξ) (by simp)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hg0 ξ) (ha.le.trans h1))]
    exact div_le_div_of_nonneg_left (hg0 ξ) ha h1
  · refine tendsto_const_nhds.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge (w ξ - a)
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    have : w ξ ≤ a + n := by
      have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [min_eq_left this]

/-- **The `N → ∞` limit: the half-Sobolev bound.** If `‖Λ_N R u‖ ≤ ε ‖u‖` for every truncation
`N ≥ a`, then `|⟨R f, f⟩| ≤ ε ∫ |𝓕 f|² / w`, i.e. `ε ‖f‖²` in the `H^{-1/2}` norm of the weight.

The hypothesis is not a substitute for the natural one: by monotone convergence in `N` it is
equivalent to `∫ w² |𝓕(R u)|² ≤ (ε ‖u‖)²`, i.e. `R : L² → H¹_w` with norm `ε`. The direction
used in practice is `trunc_bound_of_weighted`; the converse is not formalized here. -/
theorem norm_inner_le_halfSobolev (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ)
    (R : L2 →ₗ[ℂ] L2) (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hRN : ∀ (N : ℝ) (haN : a ≤ N) u,
      ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R u)‖ ≤ ε * ‖u‖)
    (f : L2) :
    ‖⟪R f, f⟫‖ ≤ ε * ∫ ξ, ‖(𝓕₂ f : L2) ξ‖ ^ 2 / w ξ :=
  ge_of_tendsto ((tendsto_integral_trunc hw ha hwa (integrable_norm_sq_L2 (𝓕₂ f))
    (fun _ => by positivity)).const_mul ε) (Filter.Eventually.of_forall fun n =>
      norm_inner_le_trunc hw ha hwa (N := a + n) (by simp) R hR hε (hRN (a + n) (by simp)) f)

/-- `∫ w² |g|²`: the squared weighted norm on the Fourier side. -/
noncomputable def wSq (w : E3 → ℝ) (g : L2) : ℝ := ∫ ξ, w ξ ^ 2 * ‖(g : E3 → ℂ) ξ‖ ^ 2

/-- `∫ w² |g|²` is a genuine integral (the integrand is integrable). -/
def WInt (w : E3 → ℝ) (g : L2) : Prop := Integrable fun ξ => w ξ ^ 2 * ‖(g : E3 → ℂ) ξ‖ ^ 2

/-- `𝓕 (R u)`. -/
noncomputable def fourierOf (R : L2 →ₗ[ℂ] L2) (u : L2) : L2 := 𝓕₂ (R u)

/-- The natural hypothesis: `R : L² → H¹_w` with norm `ε`, i.e. `∫ w² |𝓕(R u)|² ≤ (ε‖u‖)²`
(with the integrand integrable), gives the truncated bounds for every `N`. -/
theorem trunc_bound_of_weighted (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ)
    (R : L2 →ₗ[ℂ] L2) {ε : ℝ} (hε : 0 ≤ ε)
    (hint : ∀ u : L2, WInt w (fourierOf R u))
    (hH1 : ∀ u : L2, wSq w (fourierOf R u) ≤ (ε * ‖u‖) ^ 2)
    (N : ℝ) (haN : a ≤ N) (u : L2) :
    ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R u)‖ ≤ ε * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_fmul_sq]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) (hint u)
    (Filter.Eventually.of_forall fun ξ => ?_)).trans (hH1 u)
  have h0 : 0 ≤ min (w ξ) N := ha.le.trans (trunc_pos hwa haN ξ)
  dsimp only
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (min_le_left _ _) 2) (by positivity)

/-- The weight of the frozen models (#1531, #1535): `√(λ + π² |ξ|²)`. -/
noncomputable def halfWeight (lam : ℝ) (ξ : E3) : ℝ := √(lam + π ^ 2 * ‖ξ‖ ^ 2)

theorem measurable_halfWeight (lam : ℝ) : Measurable (halfWeight lam) := by
  unfold halfWeight; fun_prop

theorem sqrt_le_halfWeight {lam : ℝ} (ξ : E3) : √lam ≤ halfWeight lam ξ :=
  Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ‖ξ‖, Real.pi_pos])

/-- For Schwartz `f` the `L²` Fourier side is the classical one, so the bound reads in the
frozen models' norm: `|⟨R f, f⟩| ≤ ε ∫ |𝓕 f|² / √(λ + π²|ξ|²)`. -/
theorem norm_inner_le_halfSobolev_schwartz {lam : ℝ} (hlam : 0 < lam)
    (R : L2 →ₗ[ℂ] L2) (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hRN : ∀ (N : ℝ) (haN : √lam ≤ N) u,
      ‖fmul (measurable_trunc (measurable_halfWeight lam))
        (abs_trunc_le (Real.sqrt_pos.2 hlam) sqrt_le_halfWeight haN) (R u)‖ ≤ ε * ‖u‖)
    (f : SchwartzMap E3 ℂ) :
    ‖⟪R (f.toLp 2), f.toLp 2⟫‖ ≤ ε * ∫ ξ, ‖𝓕 (f : E3 → ℂ) ξ‖ ^ 2 / halfWeight lam ξ := by
  refine (norm_inner_le_halfSobolev (measurable_halfWeight lam) (Real.sqrt_pos.2 hlam)
    sqrt_le_halfWeight R hR hε hRN _).trans_eq ?_
  congr 1
  have e : (𝓕₂ (f.toLp 2) : L2) = (𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq f
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
  rw [e, hξ, SchwartzMap.fourier_coe]

end MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
