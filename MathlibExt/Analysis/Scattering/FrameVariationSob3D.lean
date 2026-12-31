/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.FrameVariationKN3D
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Scale-invariant `L²` and `H¹` bounds for symbols of size `ε` at scale `R` (E_frame, piece 4b)

`FrameVariationKN3D` bounds `Op(b)` on `L²` by the scaled Sobolev quantity
`B² = sup_ν ∫ (1 + R²|η|²)² |𝓕_Z b(η, ν)|² dη`. Here `B` is bounded by two `Z`-derivatives
(Plancherel for `∂_k²`, `lintegral_knWs_fourier_le`):

  `B² ≤ 2 (M₀² + 9 R⁴ M₂²) |B_R|`,  `M₀ = sup |b|`, `M₂ = sup ‖D²_Z b‖`,

and the whole chain is packaged for a symbol of size `ε` at scale `R` (`SymbolScale`:
`‖D^n_Z b(Z, ν)‖ ≤ C ε R⁻ⁿ / ⟨ν⟩`, `n ≤ 3`, support in `‖Z‖ ≤ R`):

  `‖Op(b) u‖² ≤ K (Cε)² ‖u‖²`, and `∂_k Op(b) u = Op(∂_k b) u + Op(2πiν_k b) u` with
  `‖Op(∂_k b) u‖² ≤ K (Cε/R)² ‖u‖²`, `‖Op(2πiν_k b) u‖² ≤ K (2πCε)² ‖u‖²`,

`K = 20 W |B₁|`, independent of `R`. With `ε = x_j R` this is the `(C/R + C x_j R)‖u‖` shape of
rung 4f-D; no lower bound on `x_j R` is needed.

## Main results

* `fourier_dirD`: `𝓕(∂_k f) = 2πi η_k 𝓕f`.
* `lintegral_knWs_fourier_le`: the Sobolev weight from two derivatives.
* `KNSymbol.of_C2`: uniform `C²` bounds give `KNSymbol`.
* `SymbolScale.lintegral_le`, `SymbolScale.h1_bounds`: the scale-invariant estimates.

No mathematical novelty is claimed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.FrameVariationSob3D

open MeasureTheory Real Complex
open scoped FourierTransform RealInnerProductSpace ENNReal
open MathlibExt.Analysis.Scattering.FrameVariationKN3D

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The directional derivative `∂_k f = Df(e_k)`. -/
def dirD (k : Fin 3) (f : E3 → ℂ) (Z : E3) : ℂ := fderiv ℝ f Z (eDir k)

/-- **Fourier transform of a directional derivative**: `𝓕(∂_k f)(η) = 2πi η_k 𝓕f(η)` for
`f ∈ C¹` with compact support. -/
theorem fourier_dirD {f : E3 → ℂ} (hf : ContDiff ℝ 1 f) (hs : HasCompactSupport f) (k : Fin 3)
    (η : E3) : 𝓕 (dirD k f) η = ((2 * π * η k : ℝ) * I) * 𝓕 f η := by
  have hint : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have hd : Differentiable ℝ f := hf.differentiable one_ne_zero
  have hint' : Integrable (fderiv ℝ f) :=
    (hf.continuous_fderiv one_ne_zero).integrable_of_hasCompactSupport (hs.fderiv (𝕜 := ℝ))
  have h := congrArg (fun L : E3 →L[ℝ] ℂ => L (eDir k))
    (congrFun (Real.fourier_fderiv hint hd hint') η)
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply] at h
  have e : (𝓕 (fderiv ℝ f) η) (eDir k) = 𝓕 (dirD k f) η := by
    rw [Real.fourier_eq, Real.fourier_eq, ContinuousLinearMap.integral_apply]
    · rfl
    · exact (Real.fourierIntegral_convergent_iff η).2 hint'
  rw [← e, h, innerSL_apply_apply, eDir, EuclideanSpace.inner_single_right]
  simp only [smul_eq_mul, Complex.real_smul]
  push_cast
  simp only [conj_trivial]
  ring

/-- `∂_k f` vanishes where `f` vanishes near the point (outside the ball). -/
theorem dirD_eq_zero {f : E3 → ℂ} {R : ℝ} (hsupp : ∀ Z, R < ‖Z‖ → f Z = 0) (k : Fin 3) :
    ∀ Z, R < ‖Z‖ → dirD k f Z = 0 := by
  intro Z hZ
  have hev : f =ᶠ[nhds Z] fun _ => 0 := by
    have hopen : IsOpen {W : E3 | R < ‖W‖} := isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hZ] with W hW using hsupp W hW
  simp [dirD, hev.fderiv_eq]

/-- Vanishing outside `‖Z‖ ≤ R` gives compact support. -/
theorem hasCompactSupport_of_eq_zero {f : E3 → ℂ} {R : ℝ} (hsupp : ∀ Z, R < ‖Z‖ → f Z = 0) :
    HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E3) R) ?_
  intro Z hZ
  by_contra hn
  exact hZ (hsupp Z (by simpa [Metric.mem_closedBall, dist_zero_right] using hn))

/-- `∂_k` lowers the smoothness by one. -/
theorem contDiff_dirD {n : ℕ} {f : E3 → ℂ} (hf : ContDiff ℝ (n + 1) f) (k : Fin 3) :
    ContDiff ℝ n (dirD k f) :=
  (hf.fderiv_right (m := n) (by norm_cast)).clm_apply contDiff_const

/-- `∂_k² f = D²f(e_k, e_k)`. -/
theorem dirD_dirD_eq {f : E3 → ℂ} (hf : ContDiff ℝ 2 f) (k : Fin 3) (Z : E3) :
    dirD k (dirD k f) Z = iteratedFDeriv ℝ 2 f Z ![eDir k, eDir k] := by
  rw [iteratedFDeriv_two_apply]
  have hd : DifferentiableAt ℝ (fderiv ℝ f) Z :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) Z
  have e : dirD k f = fun y => fderiv ℝ f y (eDir k) := rfl
  simp only [dirD]
  rw [e, fderiv_clm_apply hd (differentiableAt_const _)]
  simp

/-- `|∂_k² f| ≤ ‖D²f‖`. -/
theorem norm_dirD_dirD_le {f : E3 → ℂ} (hf : ContDiff ℝ 2 f) (k : Fin 3) (Z : E3) :
    ‖dirD k (dirD k f) Z‖ ≤ ‖iteratedFDeriv ℝ 2 f Z‖ := by
  rw [dirD_dirD_eq hf]
  refine ((iteratedFDeriv ℝ 2 f Z).le_opNorm _).trans_eq ?_
  simp [eDir, Fin.prod_univ_two]

/-- `‖x‖ₑ² = ofReal ‖x‖²`. -/
theorem enorm_sq_eq (x : ℂ) : ‖x‖ₑ ^ 2 = ENNReal.ofReal (‖x‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `(1 + R²|η|²)² ≤ 2 + 6R⁴ Σ_k η_k⁴`. -/
theorem knWs_le (R : ℝ) (η : E3) : knWs R η ≤ 2 + 6 * R ^ 4 * ∑ k, η k ^ 4 := by
  have hn : ‖R • η‖ ^ 2 = R ^ 2 * (η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2) := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  simp only [knWs, knW, hn, Fin.sum_univ_three]
  have h4 : 0 ≤ R ^ 4 := by positivity
  nlinarith [sq_nonneg (η 0 ^ 2 - η 1 ^ 2), sq_nonneg (η 1 ^ 2 - η 2 ^ 2),
    sq_nonneg (η 0 ^ 2 - η 2 ^ 2), sq_nonneg (R ^ 2 * (η 0 ^ 2 + η 1 ^ 2 + η 2 ^ 2) - 1),
    mul_nonneg h4 (sq_nonneg (η 0 ^ 2 - η 1 ^ 2)), mul_nonneg h4 (sq_nonneg (η 1 ^ 2 - η 2 ^ 2)),
    mul_nonneg h4 (sq_nonneg (η 0 ^ 2 - η 2 ^ 2))]

/-- Pointwise: `(1 + R²|η|²)² |f̂|² ≤ 2|f̂|² + 6R⁴ Σ_k |(∂_k² f)^|²`. -/
theorem weight_fourier_le {f : E3 → ℂ} (hf : ContDiff ℝ 2 f) {R : ℝ}
    (hsupp : ∀ Z, R < ‖Z‖ → f Z = 0) (η : E3) :
    ENNReal.ofReal (knWs R η) * ‖𝓕 f η‖ₑ ^ 2 ≤
      ENNReal.ofReal 2 * ‖𝓕 f η‖ₑ ^ 2 +
        ∑ k, ENNReal.ofReal (6 * R ^ 4) * ‖𝓕 (dirD k (dirD k f)) η‖ₑ ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hfs := hasCompactSupport_of_eq_zero hsupp
  have hd : ∀ k, ContDiff ℝ 1 (dirD k f) := fun k => contDiff_dirD (n := 1) hf k
  have hds : ∀ k, HasCompactSupport (dirD k f) := fun k =>
    hasCompactSupport_of_eq_zero (dirD_eq_zero hsupp k)
  have hF : ∀ k, ‖𝓕 (dirD k (dirD k f)) η‖ = (2 * π * |η k|) ^ 2 * ‖𝓕 f η‖ := fun k => by
    rw [fourier_dirD (hd k) (hds k), fourier_dirD hf1 hfs, norm_mul, norm_mul, norm_mul,
      norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos Real.pi_pos]
    ring
  simp_rw [enorm_sq_eq, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),
    ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 6 * R ^ 4)]
  rw [← ENNReal.ofReal_mul (knWs_pos R η).le,
    ← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity),
    ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun k _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  simp_rw [hF]
  have hW := knWs_le R η
  have hpi : (1 : ℝ) ≤ 2 * π := by linarith [Real.two_le_pi]
  have hk : ∀ k, η k ^ 4 * ‖𝓕 f η‖ ^ 2 ≤ ((2 * π * |η k|) ^ 2 * ‖𝓕 f η‖) ^ 2 := fun k => by
    have h1 : (1 : ℝ) ≤ (2 * π) ^ 4 := one_le_pow₀ hpi
    have h2 : 0 ≤ |η k| ^ 4 * ‖𝓕 f η‖ ^ 2 := by positivity
    have e1 : η k ^ 4 = |η k| ^ 4 := (Even.pow_abs (by decide) _).symm
    have e2 : ((2 * π * |η k|) ^ 2 * ‖𝓕 f η‖) ^ 2 = (2 * π) ^ 4 * (|η k| ^ 4 * ‖𝓕 f η‖ ^ 2) := by
      ring
    rw [e1, e2]
    nlinarith
  calc knWs R η * ‖𝓕 f η‖ ^ 2 ≤ (2 + 6 * R ^ 4 * ∑ k, η k ^ 4) * ‖𝓕 f η‖ ^ 2 := by gcongr
    _ = 2 * ‖𝓕 f η‖ ^ 2 + ∑ k, 6 * R ^ 4 * (η k ^ 4 * ‖𝓕 f η‖ ^ 2) := by
        rw [add_mul, Finset.mul_sum, Finset.sum_mul]; congr 1
        refine Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := by
        gcongr with k
        exact hk k

/-- `∫ |g|² ≤ M² |B_R|` for `|g| ≤ M` supported in `B_R`. -/
theorem lintegral_sq_le_of_supp {g : E3 → ℂ} {R M : ℝ} (hsupp : ∀ Z, R < ‖Z‖ → g Z = 0)
    (hb : ∀ Z, ‖g Z‖ ≤ M) :
    ∫⁻ Z, ‖g Z‖ₑ ^ 2 ≤ ENNReal.ofReal (M ^ 2) * volume (Metric.closedBall (0 : E3) R) := by
  rw [← lintegral_indicator_const measurableSet_closedBall]
  refine lintegral_mono fun Z => ?_
  by_cases hZ : Z ∈ Metric.closedBall (0 : E3) R
  · rw [Set.indicator_of_mem hZ, enorm_sq_eq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hb Z) 2)
  · rw [Set.indicator_of_notMem hZ,
      hsupp Z (by simpa [Metric.mem_closedBall, dist_zero_right] using hZ)]
    simp

/-- Continuous and supported in `B_R`: in `L¹ ∩ L²`. -/
theorem memLp_two_of_supp {g : E3 → ℂ} (hg : Continuous g) {R : ℝ}
    (hsupp : ∀ Z, R < ‖Z‖ → g Z = 0) : Integrable g ∧ MemLp g 2 :=
  ⟨hg.integrable_of_hasCompactSupport (hasCompactSupport_of_eq_zero hsupp),
    hg.memLp_of_hasCompactSupport (hasCompactSupport_of_eq_zero hsupp)⟩

/-- **The scaled Sobolev weight from two `Z`-derivatives**: for `f ∈ C²` supported in
`‖Z‖ ≤ R` with `|f| ≤ M₀` and `‖D²f‖ ≤ M₂`,
`∫ (1 + R²|η|²)² |f̂(η)|² dη ≤ 2 (M₀² + 9 R⁴ M₂²) |B_R|`. -/
theorem lintegral_knWs_fourier_le {f : E3 → ℂ} (hf : ContDiff ℝ 2 f) {R : ℝ}
    (hsupp : ∀ Z, R < ‖Z‖ → f Z = 0) {M₀ M₂ : ℝ} (h0 : ∀ Z, ‖f Z‖ ≤ M₀)
    (h2 : ∀ Z, ‖iteratedFDeriv ℝ 2 f Z‖ ≤ M₂) :
    ∫⁻ η, ENNReal.ofReal (knWs R η) * ‖𝓕 f η‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * (M₀ ^ 2 + 9 * R ^ 4 * M₂ ^ 2)) *
        volume (Metric.closedBall (0 : E3) R) := by
  have hgs : ∀ k, ∀ Z, R < ‖Z‖ → dirD k (dirD k f) Z = 0 := fun k =>
    dirD_eq_zero (dirD_eq_zero hsupp k) k
  have hgc : ∀ k, Continuous (dirD k (dirD k f)) := fun k =>
    (contDiff_dirD (n := 0) (contDiff_dirD (n := 1) hf k) k).continuous
  obtain ⟨hfi, hf2⟩ := memLp_two_of_supp hf.continuous hsupp
  have hFm : ∀ g : E3 → ℂ, Integrable g → Measurable (fun η => ‖𝓕 g η‖ₑ ^ 2) := fun g hg =>
    ((continuous_fourier_of_integrable hg).measurable.eNorm).pow_const 2
  calc ∫⁻ η, ENNReal.ofReal (knWs R η) * ‖𝓕 f η‖ₑ ^ 2
      ≤ ∫⁻ η, (ENNReal.ofReal 2 * ‖𝓕 f η‖ₑ ^ 2 +
          ∑ k, ENNReal.ofReal (6 * R ^ 4) * ‖𝓕 (dirD k (dirD k f)) η‖ₑ ^ 2) :=
        lintegral_mono fun η => weight_fourier_le hf hsupp η
    _ = ENNReal.ofReal 2 * (∫⁻ Z, ‖f Z‖ₑ ^ 2) +
          ∑ k, ENNReal.ofReal (6 * R ^ 4) * ∫⁻ Z, ‖dirD k (dirD k f) Z‖ₑ ^ 2 := by
        rw [lintegral_add_left ((hFm f hfi).const_mul _),
          lintegral_finsetSum Finset.univ fun k _ =>
            (hFm _ (memLp_two_of_supp (hgc k) (hgs k)).1).const_mul _,
          lintegral_const_mul _ (hFm f hfi), lintegral_fourier_sq hfi hf2]
        refine congrArg (fun x => ENNReal.ofReal 2 * (∫⁻ Z, ‖f Z‖ₑ ^ 2) + x)
          (Finset.sum_congr rfl fun k _ => ?_)
        obtain ⟨hi, h2'⟩ := memLp_two_of_supp (hgc k) (hgs k)
        rw [lintegral_const_mul _ (hFm _ hi), lintegral_fourier_sq hi h2']
    _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (M₀ ^ 2) * volume (Metric.closedBall (0 : E3) R)) +
          ∑ _k : Fin 3, ENNReal.ofReal (6 * R ^ 4) *
            (ENNReal.ofReal (M₂ ^ 2) * volume (Metric.closedBall (0 : E3) R)) := by
        refine add_le_add (mul_le_mul' le_rfl (lintegral_sq_le_of_supp hsupp h0))
          (Finset.sum_le_sum fun k _ => mul_le_mul' le_rfl ?_)
        exact lintegral_sq_le_of_supp (hgs k) fun Z => (norm_dirD_dirD_le hf k Z).trans (h2 Z)
    _ = _ := by
        have hM : 0 ≤ M₀ ^ 2 := sq_nonneg _
        have hN : 0 ≤ 6 * R ^ 4 := by positivity
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num), nsmul_eq_mul, ← ENNReal.ofReal_mul hN,
          ← mul_assoc, show ((3 : ℕ) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
          ← ENNReal.ofReal_mul (by norm_num), ← add_mul,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 2
        ring

/-- `|B_R| = R³ |B₁|`. -/
theorem volume_closedBall_eq {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.closedBall (0 : E3) R) =
      ENNReal.ofReal (R ^ 3 * volume.real (Metric.ball (0 : E3) 1)) := by
  rw [Measure.addHaar_closedBall _ _ hR, finrank_euclideanSpace, Fintype.card_fin,
    ENNReal.ofReal_mul (by positivity), measureReal_def,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne]

/-- A symbol with uniform `C²` bounds in `Z` satisfies the hypotheses of the `L²` estimate. -/
theorem KNSymbol.of_C2 {b : E3 → E3 → ℂ} {R M₀ M₂ : ℝ} (hR : 0 < R)
    (hc : Continuous (Function.uncurry b)) (hsupp : ∀ Z ν, R < ‖Z‖ → b Z ν = 0)
    (hd : ∀ ν, ContDiff ℝ 2 (fun Z => b Z ν)) (h0 : ∀ Z ν, ‖b Z ν‖ ≤ M₀)
    (h2 : ∀ Z ν, ‖iteratedFDeriv ℝ 2 (fun Z => b Z ν) Z‖ ≤ M₂) :
    KNSymbol b R M₀ √(2 * (M₀ ^ 2 + 9 * R ^ 4 * M₂ ^ 2) *
      (R ^ 3 * volume.real (Metric.ball (0 : E3) 1))) := by
  refine ⟨hR, hc, hsupp, h0, fun ν => ?_⟩
  have h := lintegral_knWs_fourier_le (hd ν) (fun Z hZ => hsupp Z ν hZ) (fun Z => h0 Z ν)
    (fun Z => h2 Z ν)
  rw [volume_closedBall_eq hR.le, ← ENNReal.ofReal_mul (by positivity)] at h
  rw [Real.sq_sqrt (by positivity)]
  exact h

/-- **A symbol of size `ε` at scale `R`**: supported in `‖Z‖ ≤ R`, `C³` in `Z`, with
`‖D^n_Z b(Z, ν)‖ ≤ C ε R⁻ⁿ / ⟨ν⟩` for `n ≤ 3`, and the `Z`-gradient jointly continuous. For
`E_frame` on a box, `ε = x_j R` (piece 4b-iii). -/
structure SymbolScale (b : E3 → E3 → ℂ) (R ε C : ℝ) : Prop where
  pos : 0 < R
  cont : Continuous (Function.uncurry b)
  cont_d : ∀ k : Fin 3, Continuous (Function.uncurry fun Z ν => dirD k (fun Z' => b Z' ν) Z)
  supp : ∀ Z ν, R < ‖Z‖ → b Z ν = 0
  smooth : ∀ ν, ContDiff ℝ 3 (fun Z => b Z ν)
  deriv : ∀ ν Z (n : ℕ), n ≤ 3 →
    ‖iteratedFDeriv ℝ n (fun Z => b Z ν) Z‖ ≤ C * ε / R ^ n / √(1 + ‖ν‖ ^ 2)

namespace SymbolScale

variable {b : E3 → E3 → ℂ} {R ε C : ℝ}

/-- The bounds without the `⟨ν⟩` decay. -/
theorem norm_le (h : SymbolScale b R ε C) (Z ν : E3) (n : ℕ) (hn : n ≤ 3) :
    ‖iteratedFDeriv ℝ n (fun Z => b Z ν) Z‖ ≤ C * ε / R ^ n := by
  refine (h.deriv ν Z n hn).trans ?_
  have hs : 1 ≤ √(1 + ‖ν‖ ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg ‖ν‖])
  have hCe : 0 ≤ C * ε / R ^ n := by
    have := (norm_nonneg _).trans (h.deriv ν Z n hn)
    have hs0 : 0 < √(1 + ‖ν‖ ^ 2) := by positivity
    exact (div_nonneg_iff.1 this).elim (fun h => h.1) fun h => absurd h.2 (not_le.2 hs0)
  exact div_le_self hCe hs

/-- `C ε ≥ 0`. -/
theorem nonneg (h : SymbolScale b R ε C) : 0 ≤ C * ε := by
  have := (norm_nonneg _).trans (h.norm_le 0 0 0 (by norm_num))
  simpa using this

/-- `|b| ≤ C ε`. -/
theorem norm_b_le (h : SymbolScale b R ε C) (Z ν : E3) : ‖b Z ν‖ ≤ C * ε := by
  have := h.norm_le Z ν 0 (by norm_num)
  simpa [norm_iteratedFDeriv_zero] using this

end SymbolScale

/-- `‖e_k‖ = 1`. -/
theorem norm_eDir (k : Fin 3) : ‖eDir k‖ = 1 := by
  simp [eDir, EuclideanSpace.single, PiLp.norm_single]

namespace SymbolScale

variable {b : E3 → E3 → ℂ} {R ε C : ℝ}

/-- The constant `V₁ = |B₁|` (volume of the unit ball of `ℝ³`). -/
local notation "V₁" => volume.real (Metric.ball (0 : E3) 1)

/-- `b` itself satisfies the `L²` hypotheses. -/
theorem kn (h : SymbolScale b R ε C) :
    KNSymbol b R (C * ε) √(2 * ((C * ε) ^ 2 + 9 * R ^ 4 * (C * ε / R ^ 2) ^ 2) * (R ^ 3 * V₁)) :=
  KNSymbol.of_C2 h.pos h.cont h.supp (fun ν => (h.smooth ν).of_le (by norm_num))
    (fun Z ν => h.norm_b_le Z ν) (fun Z ν => h.norm_le Z ν 2 (by norm_num))

/-- `|∂_k g| ≤ ‖Dg‖`. -/
theorem norm_dirD_le {g : E3 → ℂ} (Z : E3) (k : Fin 3) :
    ‖dirD k g Z‖ ≤ ‖iteratedFDeriv ℝ 1 g Z‖ := by
  rw [norm_iteratedFDeriv_one, dirD]
  exact ((fderiv ℝ g Z).le_opNorm _).trans_eq (by rw [norm_eDir, mul_one])

/-- `‖Dⁿ ∂_k g‖ ≤ ‖Dⁿ⁺¹ g‖`. -/
theorem norm_iteratedFDeriv_dirD_le {g : E3 → ℂ} {n : ℕ} (hg : ContDiff ℝ (n + 1) g) (Z : E3)
    (k : Fin 3) : ‖iteratedFDeriv ℝ n (dirD k g) Z‖ ≤ ‖iteratedFDeriv ℝ (n + 1) g Z‖ := by
  have e : dirD k g = (ContinuousLinearMap.apply ℝ ℂ (eDir k)) ∘ fderiv ℝ g := rfl
  have hc : ContDiffAt ℝ n (fderiv ℝ g) Z :=
    (hg.fderiv_right (m := n) (by norm_cast)).contDiffAt
  rw [e]
  refine ((ContinuousLinearMap.apply ℝ ℂ (eDir k)).norm_iteratedFDeriv_comp_left hc le_rfl).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  have hL : ‖ContinuousLinearMap.apply ℝ ℂ (eDir k)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    simpa [norm_eDir] using L.le_opNorm (eDir k)
  calc ‖ContinuousLinearMap.apply ℝ ℂ (eDir k)‖ * ‖iteratedFDeriv ℝ (n + 1) g Z‖
      ≤ 1 * ‖iteratedFDeriv ℝ (n + 1) g Z‖ := by gcongr
    _ = _ := one_mul _

/-- The `Z`-derivative symbol `∂_k b` satisfies the `L²` hypotheses (size `Cε/R`). -/
theorem kn_d (h : SymbolScale b R ε C) (k : Fin 3) :
    KNSymbol (fun Z ν => dirD k (fun Z' => b Z' ν) Z) R (C * ε / R)
      √(2 * ((C * ε / R) ^ 2 + 9 * R ^ 4 * (C * ε / R ^ 3) ^ 2) * (R ^ 3 * V₁)) := by
  refine KNSymbol.of_C2 h.pos (h.cont_d k) (fun Z ν hZ => dirD_eq_zero
    (fun Z' hZ' => h.supp Z' ν hZ') k Z hZ)
    (fun ν => contDiff_dirD (n := 2) (h.smooth ν) k) (fun Z ν => ?_) (fun Z ν => ?_)
  · exact (norm_dirD_le Z k).trans (by simpa using h.norm_le Z ν 1 (by norm_num))
  · exact (norm_iteratedFDeriv_dirD_le (n := 2) (h.smooth ν) Z k).trans
      (h.norm_le Z ν 3 le_rfl)

/-- The symbol `2πiν_k b` satisfies the `L²` hypotheses (size `2πCε`). -/
theorem kn_mul (h : SymbolScale b R ε C) (k : Fin 3) :
    KNSymbol (knMulSym b k) R (2 * π * (C * ε))
      √(2 * ((2 * π * (C * ε)) ^ 2 + 9 * R ^ 4 * (2 * π * (C * ε / R ^ 2)) ^ 2) *
        (R ^ 3 * V₁)) := by
  have hslice : ∀ ν, (fun Z => knMulSym b k Z ν) =
      fun Z => (((2 * π * ν k : ℝ) : ℂ) * Complex.I) • b Z ν := fun ν => by
    funext Z; simp [knMulSym, smul_eq_mul, mul_assoc]
  have hbd : ∀ Z ν (n : ℕ), n ≤ 3 → ‖iteratedFDeriv ℝ n (fun Z => knMulSym b k Z ν) Z‖ ≤
      2 * π * (C * ε / R ^ n) := fun Z ν n hn => by
    rw [hslice ν, iteratedFDeriv_const_smul_apply'
      (((h.smooth ν).of_le (by exact_mod_cast hn)).contDiffAt), norm_smul]
    have hc : ‖((2 * π * ν k : ℝ) : ℂ) * Complex.I‖ ≤ 2 * π * √(1 + ‖ν‖ ^ 2) := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      gcongr
      refine (PiLp.norm_apply_le ν k).trans ?_
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg ‖ν‖])
    have hs0 : 0 < √(1 + ‖ν‖ ^ 2) := by positivity
    calc ‖((2 * π * ν k : ℝ) : ℂ) * Complex.I‖ * ‖iteratedFDeriv ℝ n (fun Z => b Z ν) Z‖
        ≤ (2 * π * √(1 + ‖ν‖ ^ 2)) * (C * ε / R ^ n / √(1 + ‖ν‖ ^ 2)) :=
          mul_le_mul hc (h.deriv ν Z n hn) (norm_nonneg _) (by positivity)
      _ = 2 * π * (C * ε / R ^ n) := by field_simp
  have hcont : Continuous (Function.uncurry (knMulSym b k)) := by
    have : Function.uncurry (knMulSym b k) = fun p : E3 × E3 =>
        ((2 * π * p.2 k : ℝ) : ℂ) * Complex.I * Function.uncurry b p := by
      funext p; rfl
    rw [this]
    refine (Continuous.mul (Complex.continuous_ofReal.comp ?_) continuous_const).mul h.cont
    exact continuous_const.mul ((PiLp.continuous_apply 2 _ k).comp continuous_snd)
  refine KNSymbol.of_C2 h.pos hcont (fun Z ν hZ => by simp [knMulSym, h.supp Z ν hZ])
    (fun ν => ?_) (fun Z ν => ?_) (fun Z ν => ?_)
  · rw [hslice ν]; exact ((h.smooth ν).of_le (by norm_num)).const_smul _
  · simpa [norm_iteratedFDeriv_zero] using hbd Z ν 0 (by norm_num)
  · exact hbd Z ν 2 (by norm_num)

end SymbolScale

/-- The constant `20 · W · |B₁|` of the scale-invariant estimates. -/
def knScaleConst : ℝ := 20 * knWConst * volume.real (Metric.ball (0 : E3) 1)

/-- `K ≥ 0`. -/
theorem knScaleConst_nonneg : 0 ≤ knScaleConst :=
  mul_nonneg (mul_nonneg (by norm_num) knWConst_nonneg) measureReal_nonneg

namespace SymbolScale

variable {b : E3 → E3 → ℂ} {R ε C : ℝ}

/-- The constant bookkeeping: `(W/R³) · B² = K M₀²` when `M₂ R² = M₀`. -/
theorem const_eq {R : ℝ} (hR : 0 < R) (M₀ M₂ : ℝ) (hM : M₂ * R ^ 2 = M₀) :
    knWConstS R * √(2 * (M₀ ^ 2 + 9 * R ^ 4 * M₂ ^ 2) *
      (R ^ 3 * volume.real (Metric.ball (0 : E3) 1))) ^ 2 = knScaleConst * M₀ ^ 2 := by
  have hV : 0 ≤ volume.real (Metric.ball (0 : E3) 1) := measureReal_nonneg
  rw [Real.sq_sqrt (by positivity), knWConstS, knScaleConst, abs_of_pos hR, ← hM]
  field_simp
  ring

/-- **Scale-invariant `L²` estimate**: `‖Op(b) u‖² ≤ K (Cε)² ‖u‖²`. -/
theorem lintegral_le (h : SymbolScale b R ε C) {u : E3 → ℂ} (hu : Integrable u)
    (hu2 : MemLp u 2) (hu3 : Integrable (𝓕 u)) :
    ∫⁻ Z, ‖knOp b u Z‖ₑ ^ 2 ≤
      ENNReal.ofReal (knScaleConst * (C * ε) ^ 2) * ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  refine (knOp_lintegral_le h.kn hu hu2 hu3).trans_eq ?_
  rw [← ENNReal.ofReal_mul (knWConstS_nonneg R), const_eq h.pos _ _ (by
    have := h.pos.ne'; field_simp)]

/-- **Scale-invariant `H¹` estimate** for a symbol of size `ε` at scale `R`: the derivative of
`Op(b) u` along `e_k` is `Op(∂_k b) u + Op(2πiν_k b) u`, with
`‖Op(b) u‖² ≤ K (Cε)² ‖u‖²`, `‖Op(∂_k b) u‖² ≤ K (Cε/R)² ‖u‖²`,
`‖Op(2πiν_k b) u‖² ≤ K (2πCε)² ‖u‖²`, `K = knScaleConst`.
For `E_frame`, `ε = x_j R`: this is rung 4f-D's `(C/R + C x_j R)` shape. -/
theorem h1_bounds (h : SymbolScale b R ε C) (k : Fin 3) {u : E3 → ℂ} (hu : Integrable u)
    (hu2 : MemLp u 2) (hu3 : Integrable (𝓕 u)) :
    (∀ Z, HasDerivAt (fun t : ℝ => knOp b u (Z + t • eDir k))
      (knOp (fun Z ν => dirD k (fun Z' => b Z' ν) Z) u Z + knOp (knMulSym b k) u Z) 0) ∧
    ∫⁻ Z, ‖knOp (fun Z ν => dirD k (fun Z' => b Z' ν) Z) u Z‖ₑ ^ 2 ≤
      ENNReal.ofReal (knScaleConst * (C * ε / R) ^ 2) * ∫⁻ x, ‖u x‖ₑ ^ 2 ∧
    ∫⁻ Z, ‖knOp (knMulSym b k) u Z‖ₑ ^ 2 ≤
      ENNReal.ofReal (knScaleConst * (2 * π * (C * ε)) ^ 2) * ∫⁻ x, ‖u x‖ₑ ^ 2 := by
  have hdb : ∀ Z ν t, HasDerivAt (fun s : ℝ => b (Z + s • eDir k) ν)
      (dirD k (fun Z' => b Z' ν) (Z + t • eDir k)) t := fun Z ν t => by
    have hg := (((h.smooth ν).differentiable (by norm_num)) (Z + t • eDir k)).hasFDerivAt
    have hl : HasDerivAt (fun s : ℝ => Z + s • eDir k) (eDir k) t := by
      simpa using ((hasDerivAt_id t).smul_const (eDir k)).const_add Z
    exact hg.comp_hasDerivAt t hl
  obtain ⟨hD, h1, h2⟩ := knOp_h1 h.kn (h.kn_d k) (h.kn_mul k) hdb hu hu2 hu3
  refine ⟨hD, h1.trans_eq ?_, h2.trans_eq ?_⟩
  · rw [← ENNReal.ofReal_mul (knWConstS_nonneg R), const_eq h.pos _ _ (by
      have := h.pos.ne'; field_simp)]
  · rw [← ENNReal.ofReal_mul (knWConstS_nonneg R), const_eq h.pos _ _ (by
      have := h.pos.ne'; field_simp)]

end SymbolScale

end MathlibExt.Analysis.Scattering.FrameVariationSob3D
