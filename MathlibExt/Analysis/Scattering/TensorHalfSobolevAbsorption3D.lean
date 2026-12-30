/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib
public import MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D

/-!
# Half-Sobolev absorption for vector- and tensor-valued fields on `ℝ³` (BR-10e)

#1544 (`HalfSobolevDomainWiring3D`) and #1548 (`WeakDerivToFourierH1_3D`) prove, on `L²(ℝ³; ℂ)`:
a symmetric `R` with `‖R u‖ ≤ C₀ ‖u‖` whose output has weak coordinate derivatives bounded by
`C₁ ‖u‖` satisfies `|⟨R f, f⟩| ≤ √(λ C₀² + 3 C₁² / 4) ∫ |𝓕 f|² / √(λ + π²|ξ|²)`. This file proves
the same bound, with the same constant, on `L²(ℝ³; F)` for any complete complex inner product
space `F`, and states it on `ℂ⁶`, the Frobenius coordinates of `Sym²(ℂ³)`.

The scalar result does not apply to a vector `R` directly (its components couple through blocks
`R_ab`); the vector duality argument below tests against `F`-valued Schwartz functions and keeps
the constant `3 C₁² / 4`.

* `mulOp`, `fmul`: multiplication by a bounded measurable real `m`, and `𝓕⁻¹ m 𝓕`, on `L²(ℝ³; F)`
  (Mathlib's `Lp.fourierTransformₗᵢ` is vector-valued); `inner_fmul`, `fmul_fmul_eq_self`,
  `norm_fmul_sq`, `norm_fmul_le`;
* `norm_inner_le_halfSobolev`: #1537's abstract half-norm lemma, realized with the truncated
  multipliers `Λ_N^{±1/2}`, then `N → ∞`;
* `integral_inner_sq_le`, `wSq_le_of_weak`: weak coordinate derivatives against `F`-valued
  Schwartz test functions give `∫ (λ + π²|ξ|²) ‖𝓕 g‖² ≤ λ ‖g‖² + (C₀² + C₁² + C₂²) / 4`;
* `norm_inner_le_halfSobolev_of_weak` (headline, any `F`):
  `|⟨R f, f⟩| ≤ √(λ C₀² + 3 C₁² / 4) ∫ ‖𝓕 f(ξ)‖² / √(λ + π²|ξ|²)`;
* `symVec`, `norm_symVec_sq`: the Frobenius isometry `Sym²(ℂ³) → ℂ⁶` (off-diagonal entries
  weighted by `√2`), and `norm_inner_le_halfSobolev_tensor`: the headline for `F = ℂ⁶`;
* `weak_bound_fmul`: Fourier multipliers meet the weak hypothesis (the twin instantiates the
  headline on `ℂ⁶`).

## Scope

The remainder `R` is an abstract hypothesis here, exactly as in #1548: no tensor remainder of the
BR-10 track is shown to satisfy it. The tensor headline is stated on `ℂ⁶`-valued fields only; the
identification with `Sym²(ℂ³)` is pointwise (`norm_symVec_sq`). Not formalized: `symVec` as a
map into `𝓢(E3, ℂ⁶)`, its commuting with `𝓕`, the link to #1558's `TensorField` and
`tensorPairing`, and `R` preserving `Sym²`. Mathematics classical (Plancherel, Fourier
multipliers, duality, density of Schwartz functions); this is a vector-valued port of #1548.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D

open MathlibExt.Analysis.Scattering.FixedLambdaFrozenScalarNormalEllipticity3D (E3 norm_sq_E3)
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D (trunc_pos abs_trunc_le
  abs_sqrt_trunc_le abs_inv_sqrt_trunc_le measurable_trunc tendsto_integral_trunc halfWeight
  measurable_halfWeight sqrt_le_halfWeight)
open MathlibExt.Analysis.Scattering.WeakDerivToFourierH1_3D (bumpN bumpN_temperate abs_bumpN_le
  abs_inner_bumpN_le bumpN_eq_one ej sum_inner_ej_sq two_pi_mul_le)
open MathlibExt.Analysis.Scattering
open MeasureTheory Real SchwartzMap LineDeriv
open scoped ComplexInnerProductSpace FourierTransform

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

/-- `L²(ℝ³; F)`. -/
local notation "L2" => Lp (α := E3) F 2

/-- The Fourier transform on `L²(ℝ³; F)`. -/
local notation "𝓕₂" => Lp.fourierTransformₗᵢ E3 F

variable {m : E3 → ℝ} {M : ℝ}

/-! ### Multipliers on `L²(ℝ³; F)` -/

theorem memLp_mul (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    MemLp (fun ξ => (m ξ : ℂ) • f ξ) 2 :=
  MemLp.of_le_mul (Lp.memLp f)
    ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.smul (Lp.aestronglyMeasurable f))
    (Filter.Eventually.of_forall fun ξ => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hb ξ) (norm_nonneg _))

/-- Multiplication by a bounded measurable real function, as a linear map on `L²(ℝ³; F)`. -/
noncomputable def mulOp (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) : L2 →ₗ[ℂ] L2 where
  toFun f := (memLp_mul hm hb f).toLp _
  map_add' f g := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul hm hb (f + g)).coeFn_toLp, (memLp_mul hm hb f).coeFn_toLp,
      (memLp_mul hm hb g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_mul hm hb f).toLp _) ((memLp_mul hm hb g).toLp _)] with ξ h1 h2 h3 h4 h5
    rw [h5, h1, Pi.add_apply, h2, h3, h4, Pi.add_apply, smul_add]
  map_smul' c f := by
    refine Lp.ext ?_
    filter_upwards [(memLp_mul hm hb (c • f)).coeFn_toLp, (memLp_mul hm hb f).coeFn_toLp,
      Lp.coeFn_smul c f, Lp.coeFn_smul c ((memLp_mul hm hb f).toLp _)] with ξ h1 h2 h3 h4
    rw [RingHom.id_apply, h4, h1, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_comm]

theorem mulOp_ae (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    (mulOp hm hb f : E3 → F) =ᵐ[volume] fun ξ => (m ξ : ℂ) • f ξ :=
  (memLp_mul hm hb f).coeFn_toLp

theorem inner_mulOp (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f g : L2) :
    ⟪mulOp hm hb f, g⟫ = ⟪f, mulOp hm hb g⟫ := by
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [mulOp_ae hm hb f, mulOp_ae hm hb g] with ξ h1 h2
  rw [h1, h2, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

theorem mulOp_mulOp {m' : E3 → ℝ} {M' : ℝ} (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hm' : Measurable m') (hb' : ∀ ξ, |m' ξ| ≤ M') (h1 : ∀ ξ, m ξ * m' ξ = 1) (f : L2) :
    mulOp hm hb (mulOp hm' hb' f) = f := by
  refine Lp.ext ?_
  filter_upwards [mulOp_ae hm hb (mulOp hm' hb' f), mulOp_ae hm' hb' f] with ξ e1 e2
  rw [e1, e2, smul_smul, ← Complex.ofReal_mul, h1, Complex.ofReal_one, one_smul]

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
  rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]

omit [InnerProductSpace ℂ F] in
theorem integrable_norm_sq_L2 (f : L2) : Integrable fun ξ => ‖f ξ‖ ^ 2 :=
  (Lp.memLp f).integrable_norm_pow two_ne_zero

theorem norm_mulOp_le (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    ‖mulOp hm hb f‖ ≤ M * ‖f‖ := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_mulOp_sq, mul_pow, norm_sq_L2 f, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity)
    ((integrable_norm_sq_L2 _).const_mul _) (Filter.Eventually.of_forall fun ξ => ?_)
  have : m ξ ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hb ξ) 2
  exact mul_le_mul_of_nonneg_right this (by positivity)

theorem continuous_mulOp (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) :
    Continuous (mulOp (F := F) hm hb) :=
  AddMonoidHomClass.continuous_of_bound _ M (norm_mulOp_le hm hb)

variable [CompleteSpace F]

/-- The Fourier multiplier `𝓕⁻¹ m 𝓕` on `L²(ℝ³; F)`, for bounded measurable real `m`. -/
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
  rw [e1, e2, e3, smul_smul, ← Complex.ofReal_mul, h]

theorem norm_fmul_sq (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    ‖fmul hm hb f‖ ^ 2 = ∫ ξ, m ξ ^ 2 * ‖(𝓕₂ f : L2) ξ‖ ^ 2 := by
  rw [fmul_apply, LinearIsometryEquiv.norm_map, norm_mulOp_sq]

theorem fmul_fmul_eq_self {m' : E3 → ℝ} {M' : ℝ} (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hm' : Measurable m') (hb' : ∀ ξ, |m' ξ| ≤ M') (h1 : ∀ ξ, m ξ * m' ξ = 1) (f : L2) :
    fmul hm hb (fmul hm' hb' f) = f := by
  rw [fmul_apply, fmul_apply, LinearIsometryEquiv.apply_symm_apply, mulOp_mulOp hm hb hm' hb' h1,
    LinearIsometryEquiv.symm_apply_apply]

theorem norm_fmul_le (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M) (f : L2) :
    ‖fmul hm hb f‖ ≤ M * ‖f‖ := by
  rw [fmul_apply, LinearIsometryEquiv.norm_map]
  exact (norm_mulOp_le hm hb _).trans_eq (by rw [LinearIsometryEquiv.norm_map])

/-! ### The absorption lemma on `L²(ℝ³; F)` -/

variable {w : E3 → ℝ} {a N : ℝ}

/-- #1537's half-norm lemma on `L²(ℝ³; F)` at truncation `N`. -/
theorem norm_inner_le_trunc (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ) (haN : a ≤ N)
    (R : L2 →ₗ[ℂ] L2) (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hRN : ∀ u, ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R u)‖ ≤ ε * ‖u‖)
    (f : L2) :
    ‖⟪R f, f⟫‖ ≤ ε * ∫ ξ, ‖(𝓕₂ f : L2) ξ‖ ^ 2 / min (w ξ) N := by
  have hs : Measurable fun ξ => √(min (w ξ) N) := (measurable_trunc hw).sqrt
  have hi : Measurable fun ξ => (√(min (w ξ) N))⁻¹ := hs.inv
  set P := fmul (F := F) hs (abs_sqrt_trunc_le (w := w) (N := N))
  set Q := fmul (F := F) hi (abs_inv_sqrt_trunc_le ha hwa haN)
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

/-- **The half-Sobolev absorption bound on `L²(ℝ³; F)`** (`N → ∞`). -/
theorem norm_inner_le_halfSobolev (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ)
    (R : L2 →ₗ[ℂ] L2) (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hRN : ∀ (N : ℝ) (haN : a ≤ N) u,
      ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R u)‖ ≤ ε * ‖u‖)
    (f : L2) :
    ‖⟪R f, f⟫‖ ≤ ε * ∫ ξ, ‖(𝓕₂ f : L2) ξ‖ ^ 2 / w ξ :=
  ge_of_tendsto ((tendsto_integral_trunc hw ha hwa (integrable_norm_sq_L2 (𝓕₂ f))
    (fun _ => by positivity)).const_mul ε) (Filter.Eventually.of_forall fun n =>
      norm_inner_le_trunc hw ha hwa (N := a + n) (by simp) R hR hε (hRN (a + n) (by simp)) f)

/-- `∫ w² ‖g‖²`. -/
noncomputable def wSq (w : E3 → ℝ) (g : L2) : ℝ := ∫ ξ, w ξ ^ 2 * ‖(g : E3 → F) ξ‖ ^ 2

/-- The integrand of `wSq` is integrable. -/
def WInt (w : E3 → ℝ) (g : L2) : Prop := Integrable fun ξ => w ξ ^ 2 * ‖(g : E3 → F) ξ‖ ^ 2

/-- `R : L² → H¹_w` with norm `ε` gives the truncated bounds for every `N`. -/
theorem trunc_bound_of_weighted (hw : Measurable w) (ha : 0 < a) (hwa : ∀ ξ, a ≤ w ξ)
    (R : L2 →ₗ[ℂ] L2) {ε : ℝ} (hε : 0 ≤ ε)
    (hint : ∀ u : L2, WInt w (𝓕₂ (R u)))
    (hH1 : ∀ u : L2, wSq w (𝓕₂ (R u)) ≤ (ε * ‖u‖) ^ 2)
    (N : ℝ) (haN : a ≤ N) (u : L2) :
    ‖fmul (measurable_trunc hw) (abs_trunc_le ha hwa haN) (R u)‖ ≤ ε * ‖u‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [norm_fmul_sq]
  refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => by positivity) (hint u)
    (Filter.Eventually.of_forall fun ξ => ?_)).trans (hH1 u)
  have h0 : 0 ≤ min (w ξ) N := ha.le.trans (trunc_pos hwa haN ξ)
  dsimp only
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (min_le_left _ _) 2) (by positivity)

/-- For Schwartz `f` the `L²` Fourier side is the classical one:
`|⟨R f, f⟩| ≤ ε ∫ ‖𝓕 f‖² / √(λ + π²|ξ|²)`. -/
theorem norm_inner_le_halfSobolev_schwartz {lam : ℝ} (hlam : 0 < lam)
    (R : L2 →ₗ[ℂ] L2) (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {ε : ℝ} (hε : 0 ≤ ε)
    (hRN : ∀ (N : ℝ) (haN : √lam ≤ N) u,
      ‖fmul (measurable_trunc (measurable_halfWeight lam))
        (abs_trunc_le (Real.sqrt_pos.2 hlam) sqrt_le_halfWeight haN) (R u)‖ ≤ ε * ‖u‖)
    (f : 𝓢(E3, F)) :
    ‖⟪R (f.toLp 2), f.toLp 2⟫‖ ≤ ε * ∫ ξ, ‖𝓕 (f : E3 → F) ξ‖ ^ 2 / halfWeight lam ξ := by
  refine (norm_inner_le_halfSobolev (measurable_halfWeight lam) (Real.sqrt_pos.2 hlam)
    sqrt_le_halfWeight R hR hε hRN _).trans_eq ?_
  congr 1
  have e : (𝓕₂ (f.toLp 2) : L2) = (𝓕 f).toLp 2 := SchwartzMap.toLp_fourier_eq f
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 f).coeFn_toLp 2 volume] with ξ hξ
  rw [e, hξ, SchwartzMap.fourier_coe]

/-! ### Weak derivatives against `F`-valued test functions -/

omit [CompleteSpace F] in
/-- A Schwartz multiplication on the `L²` side is `mulOp`. -/
theorem toLp_smulLeft_eq {g : E3 → ℝ} (hg : g.HasTemperateGrowth) (hm : Measurable g)
    (hb : ∀ ξ, |g ξ| ≤ M) (χ : 𝓢(E3, F)) :
    (smulLeftCLM F g χ).toLp 2 = mulOp hm hb (χ.toLp 2) := by
  refine Lp.ext ?_
  filter_upwards [(smulLeftCLM F g χ).coeFn_toLp 2 volume, mulOp_ae hm hb (χ.toLp 2),
    χ.coeFn_toLp 2 volume] with ξ h1 h2 h3
  rw [h1, h2, h3, smulLeftCLM_apply_apply hg, Complex.coe_smul]

omit [CompleteSpace F] in
theorem norm_inner_self_L2 (f : L2) : ‖⟪f, f⟫‖ = ‖f‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast; simp

variable {ρ : E3 → ℝ} {v : E3} {B C : ℝ}

omit [CompleteSpace F] in
/-- The Fourier-side hypothesis, extended from Schwartz functions to all of `L²(ℝ³; F)` after a
bounded cut-off `ρ`. -/
theorem norm_inner_mulOp_le (G : L2) (hρt : ρ.HasTemperateGrowth) (hρm : Measurable ρ)
    (hρ1 : ∀ ξ, |ρ ξ| ≤ 1) (hℓm : Measurable fun ξ => inner ℝ ξ v * ρ ξ)
    (hℓb : ∀ ξ, |inner ℝ ξ v * ρ ξ| ≤ B)
    (hA : ∀ χ : 𝓢(E3, F),
      ‖⟪(smulLeftCLM F (fun ξ => inner ℝ ξ v) χ).toLp 2, G⟫‖ ≤ C * ‖χ.toLp 2‖) (k : L2) :
    ‖⟪mulOp hℓm hℓb k, G⟫‖ ≤ C * ‖mulOp hρm hρ1 k‖ := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ (E := E3) F 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  refine hd.induction_on k (isClosed_le ?_ ?_) fun χ => ?_
  · exact continuous_norm.comp ((continuous_mulOp hℓm hℓb).inner continuous_const)
  · exact continuous_const.mul (continuous_norm.comp (continuous_mulOp hρm hρ1))
  · rw [SchwartzMap.toLpCLM_apply]
    have hv : (fun ξ : E3 => inner ℝ ξ v).HasTemperateGrowth :=
      Function.hasTemperateGrowth_inner_left v
    have e1 : (smulLeftCLM F (fun ξ => inner ℝ ξ v) (smulLeftCLM F ρ χ)).toLp 2 =
        mulOp hℓm hℓb (χ.toLp 2) := by
      refine Lp.ext ?_
      filter_upwards [(smulLeftCLM F (fun ξ => inner ℝ ξ v) (smulLeftCLM F ρ χ)).coeFn_toLp 2
        volume, mulOp_ae hℓm hℓb (χ.toLp 2), χ.coeFn_toLp 2 volume] with ξ h1 h2 h3
      rw [h1, h2, h3, smulLeftCLM_apply_apply hv, smulLeftCLM_apply_apply hρt, smul_smul,
        Complex.coe_smul]
    rw [← e1, ← toLp_smulLeft_eq hρt hρm hρ1]
    exact hA _

omit [CompleteSpace F] in
/-- The bound with the cut-off: `∫ (⟨ξ, v⟩ ρ)² ‖G‖² ≤ C²`. -/
theorem integral_cutoff_le (G : L2) (hC : 0 ≤ C) (hρt : ρ.HasTemperateGrowth)
    (hρm : Measurable ρ) (hρ1 : ∀ ξ, |ρ ξ| ≤ 1) (hℓm : Measurable fun ξ => inner ℝ ξ v * ρ ξ)
    (hℓb : ∀ ξ, |inner ℝ ξ v * ρ ξ| ≤ B)
    (hA : ∀ χ : 𝓢(E3, F),
      ‖⟪(smulLeftCLM F (fun ξ => inner ℝ ξ v) χ).toLp 2, G⟫‖ ≤ C * ‖χ.toLp 2‖) :
    ∫ ξ, (inner ℝ ξ v * ρ ξ) ^ 2 * ‖G ξ‖ ^ 2 ≤ C ^ 2 := by
  set X := mulOp hℓm hℓb G
  have h1 := norm_inner_mulOp_le G hρt hρm hρ1 hℓm hℓb hA X
  rw [inner_mulOp, norm_inner_self_L2] at h1
  have h2 : ‖X‖ ^ 2 ≤ C * ‖X‖ := h1.trans (mul_le_mul_of_nonneg_left
    ((norm_mulOp_le hρm hρ1 X).trans_eq (one_mul _)) hC)
  have h3 : ‖X‖ ≤ C := by
    rcases (norm_nonneg X).lt_or_eq with h | h
    · nlinarith
    · rw [← h]; exact hC
  rw [← norm_mulOp_sq hℓm hℓb G]
  exact pow_le_pow_left₀ (norm_nonneg _) h3 2

omit [CompleteSpace F] in
/-- **Fourier-side bridge.** If `|⟨⟨·, v⟩ χ, G⟩| ≤ C ‖χ‖` for every Schwartz `χ`, then
`⟨ξ, v⟩ G ∈ L²` with `∫ ⟨ξ, v⟩² |G|² ≤ C²`. -/
theorem integral_inner_sq_le (G : L2) (hC : 0 ≤ C)
    (hA : ∀ χ : 𝓢(E3, F),
      ‖⟪(smulLeftCLM F (fun ξ => inner ℝ ξ v) χ).toLp 2, G⟫‖ ≤ C * ‖χ.toLp 2‖) :
    Integrable (fun ξ => inner ℝ ξ v ^ 2 * ‖G ξ‖ ^ 2) ∧
      ∫ ξ, inner ℝ ξ v ^ 2 * ‖G ξ‖ ^ 2 ≤ C ^ 2 := by
  set Φ : E3 → ℝ := fun ξ => inner ℝ ξ v ^ 2 * ‖G ξ‖ ^ 2 with hF
  have hF0 : ∀ ξ, 0 ≤ Φ ξ := fun ξ => by positivity
  have hGm : Measurable fun ξ => ‖G ξ‖ ^ 2 :=
    (Lp.stronglyMeasurable G).norm.measurable.pow_const 2
  have hFm : Measurable Φ := ((by fun_prop : Measurable fun ξ : E3 => inner ℝ ξ v).pow_const 2).mul
    hGm
  -- each truncated integral is bounded
  have hN : ∀ N : ℕ, ∫⁻ ξ, ENNReal.ofReal ((Metric.ball (0 : E3) (N + 1)).indicator Φ ξ) ≤
      ENNReal.ofReal (C ^ 2) := by
    intro N
    have hρm : Measurable (bumpN N : E3 → ℝ) := (bumpN N).continuous.measurable
    have hℓm : Measurable fun ξ => inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ := by fun_prop
    have hb := integral_cutoff_le G hC (bumpN_temperate N) hρm (abs_bumpN_le N) hℓm
      (abs_inner_bumpN_le N v) hA
    have hI : Integrable fun ξ => (inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ) ^ 2 * ‖G ξ‖ ^ 2 := by
      refine ((integrable_norm_sq_L2 G).const_mul ((‖v‖ * (N + 2)) ^ 2)).mono'
        ((hℓm.pow_const 2).mul hGm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have : (inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ) ^ 2 ≤ (‖v‖ * (N + 2)) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_inner_bumpN_le N v ξ) 2
      exact mul_le_mul_of_nonneg_right this (by positivity)
    calc ∫⁻ ξ, ENNReal.ofReal ((Metric.ball (0 : E3) (N + 1)).indicator Φ ξ)
        ≤ ∫⁻ ξ, ENNReal.ofReal ((inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ) ^ 2 * ‖G ξ‖ ^ 2) := by
          refine lintegral_mono fun ξ => ENNReal.ofReal_le_ofReal ?_
          by_cases h : ξ ∈ Metric.ball (0 : E3) (N + 1)
          · rw [Set.indicator_of_mem h, bumpN_eq_one (by simpa using (Metric.mem_ball.1 h).le),
              mul_one]
          · rw [Set.indicator_of_notMem h]; positivity
      _ = ENNReal.ofReal (∫ ξ, (inner ℝ ξ v * (bumpN N : E3 → ℝ) ξ) ^ 2 * ‖G ξ‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hI
            (Filter.Eventually.of_forall fun ξ => by positivity)).symm
      _ ≤ ENNReal.ofReal (C ^ 2) := ENNReal.ofReal_le_ofReal hb
  -- monotone convergence
  have hmono : Monotone fun N : ℕ => fun ξ =>
      ENNReal.ofReal ((Metric.ball (0 : E3) (N + 1)).indicator Φ ξ) := by
    intro N N' hNN' ξ
    have h0 : (N : ℝ) ≤ N' := by exact_mod_cast hNN'
    have h1 : (N : ℝ) + 1 ≤ N' + 1 := by linarith
    exact ENNReal.ofReal_le_ofReal (Set.indicator_le_indicator_of_subset
      (Metric.ball_subset_ball h1) hF0 ξ)
  have hsup : ∀ ξ, ⨆ N : ℕ, ENNReal.ofReal ((Metric.ball (0 : E3) (N + 1)).indicator Φ ξ) =
      ENNReal.ofReal (Φ ξ) := by
    intro ξ
    refine le_antisymm (iSup_le fun N => ENNReal.ofReal_le_ofReal
      (Set.indicator_le_self' (fun _ _ => hF0 _) ξ)) ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖ξ‖
    refine le_iSup_of_le N (le_of_eq ?_)
    rw [Set.indicator_of_mem (by rw [Metric.mem_ball, dist_zero_right]; linarith)]
  have hlin : ∫⁻ ξ, ENNReal.ofReal (Φ ξ) ≤ ENNReal.ofReal (C ^ 2) := by
    rw [← funext hsup, lintegral_iSup (fun N => (hFm.indicator measurableSet_ball).ennreal_ofReal)
      hmono]
    exact iSup_le hN
  have hInt : Integrable Φ := by
    refine ⟨hFm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hF0)]
    exact hlin.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hInt, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hF0)
    hFm.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hlin


/-- The weak derivative bound, read on the Fourier side. -/
theorem fourier_side_of_weak (g : L2)
    (hW : ∀ ψ : 𝓢(E3, F), ‖⟪(∂_{v} ψ).toLp 2, g⟫‖ ≤ C * ‖ψ.toLp 2‖) (χ : 𝓢(E3, F)) :
    ‖⟪(smulLeftCLM F (fun ξ => inner ℝ ξ v) χ).toLp 2, (𝓕₂ g : L2)⟫‖ ≤
      C / (2 * π) * ‖χ.toLp 2‖ := by
  set ψ : 𝓢(E3, F) := 𝓕⁻ χ
  have hχ : 𝓕 ψ = χ := FourierInvPair.fourier_fourierInv_eq χ
  have h := hW ψ
  have e0 : (𝓕₂ ((∂_{v} ψ).toLp 2) : L2) = (𝓕 (∂_{v} ψ)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  have es : ∀ (c : ℂ) (f : 𝓢(E3, F)), (c • f).toLp 2 = c • f.toLp 2 := fun c f => by
    have := (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E3)).map_smul c f
    rwa [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply] at this
  rw [← (𝓕₂).inner_map_map, e0, SchwartzMap.fourier_lineDerivOp_eq,
    hχ, es, inner_smul_left, norm_mul, ← SchwartzMap.norm_fourier_toL2_eq ψ,
    hχ] at h
  have e : ‖(starRingEnd ℂ) (2 * π * Complex.I)‖ = 2 * π := by
    rw [RCLike.norm_conj, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pi_pos]; norm_num
  rw [e] at h
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith


omit [CompleteSpace F] in
theorem wSq_le_aux {lam : ℝ} (hlam : 0 ≤ lam) (G : L2) {c : Fin 3 → ℝ}
    (hj : ∀ j, Integrable (fun ξ => inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2) ∧
      ∫ ξ, inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2 ≤ c j ^ 2) :
    WInt (halfWeight lam) G ∧ wSq (halfWeight lam) G ≤ lam * ‖G‖ ^ 2 + π ^ 2 * ∑ j, c j ^ 2 := by
  have hw2 : ∀ ξ, halfWeight lam ξ ^ 2 = lam + π ^ 2 * ‖ξ‖ ^ 2 := fun ξ =>
    Real.sq_sqrt (by positivity)
  have e : (fun ξ => halfWeight lam ξ ^ 2 * ‖G ξ‖ ^ 2) = fun ξ =>
      lam * ‖G ξ‖ ^ 2 + π ^ 2 * ∑ j : Fin 3, inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2 := by
    funext ξ; rw [hw2, sum_inner_ej_sq, ← Finset.sum_mul]; ring
  have hS : Integrable fun ξ => ∑ j : Fin 3, inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2 :=
    integrable_finsetSum _ fun j _ => (hj j).1
  have hI : Integrable fun ξ => lam * ‖G ξ‖ ^ 2 +
      π ^ 2 * ∑ j : Fin 3, inner ℝ ξ (ej j) ^ 2 * ‖G ξ‖ ^ 2 :=
    ((integrable_norm_sq_L2 G).const_mul lam).add (hS.const_mul _)
  refine ⟨by unfold WInt; rw [e]; exact hI, ?_⟩
  unfold wSq
  rw [e, integral_add ((integrable_norm_sq_L2 G).const_mul lam) (hS.const_mul _),
    integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ => (hj j).1,
    ← norm_sq_L2]
  gcongr with j
  exact (hj j).2

/-- **Weak derivatives to the weighted Fourier norm.** If `g ∈ L²` has weak derivatives along
the coordinate directions bounded by `C_j` against Schwartz test functions, then
`∫ (λ + π² |ξ|²) |𝓕 g|² ≤ λ ‖g‖² + (C₀² + C₁² + C₂²) / 4`. -/
theorem wSq_le_of_weak {lam : ℝ} (hlam : 0 ≤ lam) (g : L2) {C : Fin 3 → ℝ} (hC : ∀ j, 0 ≤ C j)
    (hW : ∀ j (ψ : 𝓢(E3, F)), ‖⟪(∂_{ej j} ψ).toLp 2, g⟫‖ ≤ C j * ‖ψ.toLp 2‖) :
    WInt (halfWeight lam) (𝓕₂ g) ∧
      wSq (halfWeight lam) (𝓕₂ g) ≤ lam * ‖g‖ ^ 2 + (∑ j, C j ^ 2) / 4 := by
  have h := wSq_le_aux hlam (𝓕₂ g) (c := fun j => C j / (2 * π)) fun j =>
    integral_inner_sq_le (v := ej j) (𝓕₂ g) (div_nonneg (hC j) (by positivity))
      (fourier_side_of_weak g (hW j))
  refine ⟨h.1, h.2.trans_eq ?_⟩
  rw [LinearIsometryEquiv.norm_map, Finset.mul_sum, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have := pi_pos.ne'
  field_simp; ring


omit [CompleteSpace F] in
/-- A weak bound proved for Schwartz inputs `u` (as #1542 states its bound) extends to all
`u ∈ L²` once `R` is bounded: for fixed `ψ` both sides are continuous in `u`. -/
theorem weak_extend (R : L2 →ₗ[ℂ] L2) {C₀ C₁ : ℝ} (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖) {v : E3}
    (hS : ∀ u ψ : 𝓢(E3, F),
      ‖⟪(∂_{v} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤ C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (u : L2) (ψ : 𝓢(E3, F)) :
    ‖⟪(∂_{v} ψ).toLp 2, R u⟫‖ ≤ C₁ * ‖u‖ * ‖ψ.toLp 2‖ := by
  have hd : DenseRange (SchwartzMap.toLpCLM ℝ (E := E3) F 2 volume) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have hRc : Continuous R := AddMonoidHomClass.continuous_of_bound R C₀ hR0
  refine hd.induction_on u (isClosed_le ?_ ?_) fun χ => ?_
  · exact continuous_norm.comp (continuous_const.inner hRc)
  · exact (continuous_const.mul continuous_norm).mul continuous_const
  · rw [SchwartzMap.toLpCLM_apply]; exact hS χ ψ

/-- **Into #1544.** If `‖R u‖ ≤ C₀ ‖u‖` and the weak coordinate derivatives of `R u` are bounded
by `C₁ ‖u‖` for Schwartz `u` (extended to `L²` by `weak_extend`), then the truncated bounds of
#1544 hold with `ε = √(λ C₀² + 3 C₁² / 4)`. -/
theorem trunc_bound_of_weak {lam : ℝ} (hlam : 0 < lam) (R : L2 →ₗ[ℂ] L2) {C₀ C₁ : ℝ}
    (hC₁ : 0 ≤ C₁) (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖)
    (hW : ∀ j (u ψ : 𝓢(E3, F)),
      ‖⟪(∂_{ej j} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤ C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (N : ℝ) (haN : √lam ≤ N) (u : L2) :
    ‖fmul (measurable_trunc (measurable_halfWeight lam))
        (abs_trunc_le (Real.sqrt_pos.2 hlam) sqrt_le_halfWeight haN) (R u)‖ ≤
      √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ‖u‖ := by
  have key : ∀ u : L2, WInt (halfWeight lam) (𝓕₂ (R u)) ∧
      wSq (halfWeight lam) (𝓕₂ (R u)) ≤ (√(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ‖u‖) ^ 2 := by
    intro u
    have h := wSq_le_of_weak hlam.le (R u) (C := fun _ => C₁ * ‖u‖) (fun _ => by positivity)
      (fun j ψ => weak_extend R hR0 (hW j) u ψ)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [Fin.sum_univ_three, mul_pow (√_), Real.sq_sqrt (by positivity)]
    have h0 : ‖R u‖ ^ 2 ≤ (C₀ * ‖u‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hR0 u) 2
    nlinarith [hlam.le]
  exact trunc_bound_of_weighted (measurable_halfWeight lam) (Real.sqrt_pos.2 hlam)
    sqrt_le_halfWeight R (by positivity) (fun u => (key u).1) (fun u => (key u).2) N haN u

/-- **Headline: weak `L² → H¹` bounds give the half-Sobolev absorption bound.** A symmetric `R`
on `L²(ℝ³)` with `‖R u‖ ≤ C₀ ‖u‖` and weak coordinate derivatives of `R u` bounded by `C₁ ‖u‖`
(for Schwartz inputs `u`, tested on Schwartz `ψ`: the form of #1542's bound) satisfies, for
Schwartz `f`,
`|⟨R f, f⟩| ≤ √(λ C₀² + 3 C₁² / 4) ∫ |𝓕 f|² / √(λ + π² |ξ|²)`. -/
theorem norm_inner_le_halfSobolev_of_weak {lam : ℝ} (hlam : 0 < lam) (R : L2 →ₗ[ℂ] L2)
    (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖)
    (hW : ∀ j (u ψ : 𝓢(E3, F)),
      ‖⟪(∂_{ej j} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤ C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (f : 𝓢(E3, F)) :
    ‖⟪R (f.toLp 2), f.toLp 2⟫‖ ≤
      √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ∫ ξ, ‖𝓕 (f : E3 → F) ξ‖ ^ 2 / halfWeight lam ξ :=
  norm_inner_le_halfSobolev_schwartz hlam R hR (Real.sqrt_nonneg _)
    (trunc_bound_of_weak hlam R hC₁ hR0 hW) f

omit [CompleteSpace F] in
/-- Moving `⟨ξ, v⟩` across the inner product. -/
theorem inner_smulLeft_mulOp (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hℓm : Measurable fun ξ => inner ℝ ξ v * m ξ) (hℓb : ∀ ξ, |inner ℝ ξ v * m ξ| ≤ B)
    (χ : 𝓢(E3, F)) (G : L2) :
    ⟪(smulLeftCLM F (fun ξ => inner ℝ ξ v) χ).toLp 2, mulOp hm hb G⟫ =
      ⟪χ.toLp 2, mulOp hℓm hℓb G⟫ := by
  have hv : (fun ξ : E3 => inner ℝ ξ v).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left v
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(smulLeftCLM F (fun ξ => inner ℝ ξ v) χ).coeFn_toLp 2 volume,
    χ.coeFn_toLp 2 volume, mulOp_ae hm hb G, mulOp_ae hℓm hℓb G] with ξ h1 h2 h3 h4
  rw [h1, h2, h3, h4, smulLeftCLM_apply_apply hv, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

/-- **Fourier multipliers satisfy the weak hypothesis.** If `|⟨ξ, v⟩ m(ξ)| ≤ B`, the weak
derivative along `v` of `𝓕⁻¹ m 𝓕 u` is bounded by `2π B ‖u‖`. -/
theorem weak_bound_fmul (hm : Measurable m) (hb : ∀ ξ, |m ξ| ≤ M)
    (hℓm : Measurable fun ξ => inner ℝ ξ v * m ξ) (hℓb : ∀ ξ, |inner ℝ ξ v * m ξ| ≤ B)
    (u : L2) (ψ : 𝓢(E3, F)) :
    ‖⟪(∂_{v} ψ).toLp 2, fmul hm hb u⟫‖ ≤ 2 * π * B * ‖u‖ * ‖ψ.toLp 2‖ := by
  have hv : (fun ξ : E3 => inner ℝ ξ v).HasTemperateGrowth :=
    Function.hasTemperateGrowth_inner_left v
  have e0 : (𝓕₂ ((∂_{v} ψ).toLp 2) : L2) = (𝓕 (∂_{v} ψ)).toLp 2 :=
    SchwartzMap.toLp_fourier_eq _
  have es : ∀ (c : ℂ) (f : 𝓢(E3, F)), (c • f).toLp 2 = c • f.toLp 2 := fun c f => by
    have := (SchwartzMap.toLpCLM ℂ F 2 (volume : Measure E3)).map_smul c f
    rwa [SchwartzMap.toLpCLM_apply, SchwartzMap.toLpCLM_apply] at this
  have e2 := inner_smulLeft_mulOp hm hb hℓm hℓb (𝓕 ψ) (𝓕₂ u)
  rw [← (𝓕₂).inner_map_map, e0, SchwartzMap.fourier_lineDerivOp_eq, es, inner_smul_left,
    fmul_apply, LinearIsometryEquiv.apply_symm_apply, e2, norm_mul]
  have e : ‖(starRingEnd ℂ) (2 * π * Complex.I)‖ = 2 * π := by
    rw [RCLike.norm_conj, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos pi_pos]; norm_num
  rw [e]
  have h1 := norm_inner_le_norm (𝕜 := ℂ) ((𝓕 ψ).toLp 2) (mulOp hℓm hℓb (𝓕₂ u))
  have h2 := norm_mulOp_le hℓm hℓb (𝓕₂ u)
  rw [LinearIsometryEquiv.norm_map] at h2
  have h3 : ‖(𝓕 ψ).toLp 2‖ = ‖ψ.toLp 2‖ := SchwartzMap.norm_fourier_toL2_eq ψ
  rw [h3] at h1
  exact two_pi_mul_le h1 h2 (norm_nonneg _)




/-! ### Symmetric 2-tensor fields -/

section Tensor

/-- `ℂ⁶`, the coordinate space of `Sym²(ℂ³)`. -/
abbrev C6 : Type := EuclideanSpace ℂ (Fin 6)

/-- The Frobenius isometry `Sym²(ℂ³) → ℂ⁶`: the three diagonal entries, then the three
off-diagonal entries `H₀₁, H₀₂, H₁₂` weighted by `√2`. -/
def symVec (H : Matrix (Fin 3) (Fin 3) ℂ) : C6 :=
  !₂[H 0 0, H 1 1, H 2 2, (√2 : ℂ) * H 0 1, (√2 : ℂ) * H 0 2, (√2 : ℂ) * H 1 2]

/-- **`symVec` is the Frobenius norm on symmetric matrices**:
`‖symVec H‖² = Σᵢⱼ |Hᵢⱼ|²` when `Hᵀ = H`. -/
theorem norm_symVec_sq {H : Matrix (Fin 3) (Fin 3) ℂ} (hH : H.transpose = H) :
    ‖symVec H‖ ^ 2 = ∑ i, ∑ j, ‖H i j‖ ^ 2 := by
  have h10 : H 1 0 = H 0 1 := congrFun (congrFun hH 0) 1
  have h20 : H 2 0 = H 0 2 := congrFun (congrFun hH 0) 2
  have h21 : H 2 1 = H 1 2 := congrFun (congrFun hH 1) 2
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [symVec, Fin.sum_univ_six, Fin.sum_univ_three, h10, h20, h21]
  simp [mul_pow, sq_abs]
  ring

/-- `symVec` is linear. -/
theorem symVec_add (H K : Matrix (Fin 3) (Fin 3) ℂ) : symVec (H + K) = symVec H + symVec K := by
  ext i; fin_cases i <;> simp [symVec, mul_add]

/-- **Headline on `ℂ⁶`, the Frobenius coordinates of `Sym²(ℂ³)`.** On `L²(ℝ³; ℂ⁶)` (pointwise
`‖symVec H‖ = ‖H‖_F` for symmetric `H`, `norm_symVec_sq`), a symmetric `R` with
`‖R u‖ ≤ C₀ ‖u‖` whose output has weak coordinate derivatives bounded by `C₁ ‖u‖` (tested on
`ℂ⁶`-valued Schwartz functions) satisfies, for every Schwartz field `f`,
`|⟨R f, f⟩| ≤ √(λ C₀² + 3 C₁² / 4) ∫ ‖𝓕 f(ξ)‖² / √(λ + π² |ξ|²)`. -/
theorem norm_inner_le_halfSobolev_tensor {lam : ℝ} (hlam : 0 < lam)
    (R : Lp (α := E3) C6 2 →ₗ[ℂ] Lp (α := E3) C6 2)
    (hR : ∀ u v, ⟪R u, v⟫ = ⟪u, R v⟫) {C₀ C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hR0 : ∀ u, ‖R u‖ ≤ C₀ * ‖u‖)
    (hW : ∀ j (u ψ : 𝓢(E3, C6)),
      ‖⟪(∂_{ej j} ψ).toLp 2, R (u.toLp 2)⟫‖ ≤ C₁ * ‖u.toLp 2‖ * ‖ψ.toLp 2‖)
    (f : 𝓢(E3, C6)) :
    ‖⟪R (f.toLp 2), f.toLp 2⟫‖ ≤
      √(lam * C₀ ^ 2 + 3 * C₁ ^ 2 / 4) * ∫ ξ, ‖𝓕 (f : E3 → C6) ξ‖ ^ 2 / halfWeight lam ξ :=
  norm_inner_le_halfSobolev_of_weak hlam R hR hC₁ hR0 hW f

end Tensor

end MathlibExt.Analysis.Scattering.TensorHalfSobolevAbsorption3D
