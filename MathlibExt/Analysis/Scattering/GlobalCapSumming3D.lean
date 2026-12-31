/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GlobalCapDuality3D
public import MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D

/-!
# The summing step in the global cap chart

`GlobalCapBoxPatching3D` (#1597) patches single-box bounds into `LensCapCoercivity` under five
hypotheses on an abstract norm `N` and an abstract partition. `GlobalCapDuality3D` fixes `N` to the
`H^{-1/2}_λ` form `capHalfNorm` of `u = scaled h c (framed O x₀ d F)` in the global cap chart
`ζ = (p₀ / √h, p₁ / √h, (‖p‖² - c²) / (2h))`, `p = O (z + d x₀)`, and proves the duality bound.
This file fixes the partition to the grid of side-`σ` cubes in `ζ`, pulled back to the cap, and
proves the summing bound from the `L²` summing theorem of `HalfSobolevBoxSumming3D` (#1599).

In `ζ` the pulled-back grid is exactly `gridChi σ N`, so the summing constant is #1599's
`Cov = (1 + G / (2 √λ))²` with `G = √27 C_ρ / σ` and `C_ρ ≥ sup |ρ'|`. It is independent of `h`
and of the number of cells. The number of cells per direction, `2 N + 1` with
`N = ⌈B / σ⌉ + 1`, grows as `h → 0`, because the chart image of the cap has size
`B = O(1 / h)`.

## Main results

* `chart_summing`: for `u ∈ L¹ ∩ L²` with `∑ₖ χₖ² = 1` where `u ≠ 0`,
  `∫ |𝓕 u|² / w ≤ Cov ∑ₖ ∫ |𝓕 (χₖ u)|² / w`, with `w = √(λ + π²|ξ|²)`.
* `scaled_capGrid_eq`: in the chart variable the pulled-back grid is the grid itself.
* `capHalfNorm_le_sum`: the hypothesis `hsum` of #1597 for `capHalfNorm` and the pulled-back grid.
* `sum_capGrid_sq_le`, `sum_capGrid_sq_cap`: `∑ χ² ≤ 1` everywhere and `= 1` on the cap.
* `lensCapCoercivity_of_grid` (headline): `LensCapCoercivity` from the box bound, the defect bound
  and the integrability, for this norm and this partition, with `ε ≤ c / Cov`.

## What is not proved

* The box bound `hbox` (R1, #1603 in the global chart), the defect bound `hdef` (R2) and the
  integrability `hint` remain hypotheses.
* The lens needs `d > 0` and `(1 - d²) r² < ((1 + d) r - η)²`, as in `GlobalCapDuality3D`.
* For `h ≤ 0` the partition is replaced by the single function `1`. This only fills in the
  hypotheses of #1597, which are stated for every `h`; they are used only for `0 < h < h₀`.

## References

No mathematical novelty is claimed. The patching of local estimates by a partition of unity is
standard; the route is that of A. Vasy, *A semiclassical approach to geometric X-ray transforms in
the presence of convexity*, arXiv:2012.14307.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory Set Filter Real
open scoped FourierTransform ContDiff
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.HalfSobolevDomainWiring3D
open MathlibExt.Analysis.Scattering.HalfSobolevBoxSumming3D
open MathlibExt.Analysis.Scattering.FourierPlancherelL1L2

noncomputable section

namespace MathlibExt.Analysis.Scattering.GlobalCapSumming3D

/-! ## The grid in the chart variable -/

theorem continuous_gridChi (σ : ℝ) (N : ℤ) (k : Cell N) : Continuous (gridChi σ N k) := by
  unfold gridChi
  exact continuous_finsetProd _ fun i _ => contDiff_rho.continuous.comp
    (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.div_const σ).sub continuous_const)

theorem continuous_gridChiD_apply (σ : ℝ) (N : ℤ) (k : Cell N) (v : E3) :
    Continuous fun x => gridChiD σ N k x v := by
  simp only [gridChiD, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, facD]
  refine continuous_finsetSum _ fun i _ => ?_
  have hp : ∀ j : Fin 3, Continuous fun x : E3 => x j / σ - ((k j : ℤ) : ℝ) := fun j =>
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).continuous.div_const σ).sub continuous_const
  refine (continuous_finsetProd _ fun j _ => contDiff_rho.continuous.comp (hp j)).mul ?_
  exact ((continuous_deriv_rho.comp (hp i)).div_const σ).mul continuous_const

theorem abs_rho_le_one (t : ℝ) : |rho t| ≤ 1 := by
  unfold rho
  rw [abs_mul]
  calc _ ≤ 1 * 1 := mul_le_mul (abs_sin_le_one _) (abs_cos_le_one _) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem abs_gridChi_le_one (σ : ℝ) (N : ℤ) (k : Cell N) (x : E3) : |gridChi σ N k x| ≤ 1 := by
  unfold gridChi
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_rho_le_one _

/-- A bound for `|ρ'|`. -/
def rhoC : ℝ := Classical.choose exists_deriv_rho_bound

theorem rhoC_nonneg : 0 ≤ rhoC := (Classical.choose_spec exists_deriv_rho_bound).1

theorem abs_deriv_rho_le (t : ℝ) : |deriv rho t| ≤ rhoC :=
  (Classical.choose_spec exists_deriv_rho_bound).2 t

/-- The gradient bound of the grid at scale `M`: `√27 C_ρ / M`. -/
def gridG (M : ℝ) : ℝ := √27 * rhoC / M

theorem gridG_nonneg {M : ℝ} (hM : 0 < M) : 0 ≤ gridG M := by
  unfold gridG; have := rhoC_nonneg; positivity

theorem sum_norm_gridChiD_sq_le_gridG {M : ℝ} (hM : 0 < M) (N : ℤ) (x : E3) :
    ∑ k : Cell N, ‖gridChiD M N k x‖ ^ 2 ≤ gridG M ^ 2 := by
  have := sum_norm_gridChiD_sq_le hM abs_deriv_rho_le N x
  rw [gridG, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
  exact this

theorem mem_gridChi_mul {M : ℝ} {N : ℤ} (k : Cell N) {u : E3 → ℂ} (hu1 : Integrable u)
    (hu2 : MemLp u 2) :
    Integrable (fun ζ => (gridChi M N k ζ : ℂ) * u ζ) ∧
      MemLp (fun ζ => (gridChi M N k ζ : ℂ) * u ζ) 2 := by
  have hm : ∀ {v : E3 → ℂ}, AEStronglyMeasurable v →
      AEStronglyMeasurable (fun ζ => (gridChi M N k ζ : ℂ) * v ζ) := fun hv =>
    (Complex.continuous_ofReal.comp (continuous_gridChi M N k)).aestronglyMeasurable.mul hv
  have hb : ∀ ζ, ‖(gridChi M N k ζ : ℂ) * u ζ‖ ≤ ‖u ζ‖ := fun ζ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_gridChi_le_one _ _ _ _)
  exact ⟨hu1.mono (hm hu1.aestronglyMeasurable) (Eventually.of_forall hb),
    hu2.of_le (hm hu2.aestronglyMeasurable) (Eventually.of_forall hb)⟩

theorem integral_fourierL2_eq {lam : ℝ} {u : E3 → ℂ} (hu1 : Integrable u) (hu2 : MemLp u 2) :
    ∫ ξ, ‖((Lp.fourierTransformₗᵢ E3 ℂ (hu2.toLp u) : Lp ℂ 2) : E3 → ℂ) ξ‖ ^ 2 /
        halfWeight lam ξ = ∫ ξ, ‖𝓕 u ξ‖ ^ 2 / halfWeight lam ξ :=
  integral_congr_ae ((fourier_toLp_ae_eq hu1 hu2).mono fun ξ h => by
    simp only
    rw [← h]
    rfl)

/-- **The summing step in the chart variable.** For `u ∈ L¹ ∩ L²` with `∑ χ_k² = 1` where
`u ≠ 0`, the `H^{-1/2}_λ` form of `u` is at most `Cov` times the sum over the grid. -/
theorem chart_summing {lam M : ℝ} (hl : 0 < lam) (hM : 0 < M) (N : ℤ) {u : E3 → ℂ}
    (hu1 : Integrable u) (hu2 : MemLp u 2)
    (hu : ∀ ζ, u ζ ≠ 0 → ∑ k : Cell N, gridChi M N k ζ ^ 2 = 1) :
    ∫ ξ, ‖𝓕 u ξ‖ ^ 2 / halfWeight lam ξ ≤ sumConst lam (gridG M) (gridG M) *
      ∑ k : Cell N, ∫ ξ, ‖𝓕 (fun ζ => (gridChi M N k ζ : ℂ) * u ζ) ξ‖ ^ 2 /
        halfWeight lam ξ := by
  have hb := fun k : Cell N => mem_gridChi_mul (M := M) k hu1 hu2
  have hG := gridG_nonneg hM
  have key := halfSobolevSummingL2_of (χ := gridChi M N) (χ' := gridChiD M N) (L := gridG M)
    (G := gridG M) (lam := lam) (fun k x => hasFDerivAt_gridChi M N k x)
    (fun k => (continuous_gridChi M N k).measurable)
    (fun k v => (continuous_gridChiD_apply M N k v).measurable) hG hG
    (sum_sq_sub_le_of_grad hG (fun k x => hasFDerivAt_gridChi M N k x)
      (sum_norm_gridChiD_sq_le_gridG hM N))
    (sum_norm_gridChiD_sq_le_gridG hM N) hl (sum_gridChi_sq_le M N)
    (hu2.toLp u) (fun k => (hb k).2.toLp _)
    (hu2.coeFn_toLp.mono fun x hx h => hu x (hx ▸ h))
    (fun k => by
      filter_upwards [(hb k).2.coeFn_toLp, hu2.coeFn_toLp] with x h1 h2
      rw [h1, h2])
  rw [integral_fourierL2_eq hu1 hu2] at key
  simp only [integral_fourierL2_eq (hb _).1 (hb _).2] at key
  exact key

/-! ## The grid pulled back to the cap -/

/-- The grid of side-`M` cubes in the global cap chart, indexed by `ℤ³`:
`χ_k(z) = ∏ᵢ ρ(ζᵢ / M - kᵢ)` with `ζ = chart h c (O (z + d x₀))`. -/
def capGrid (M h c : ℝ) (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d : ℝ) (k : Fin 3 → ℤ) (z : E3) : ℝ :=
  ∏ i, rho (chart h c (O (z + d • x₀)) i / M - k i)

/-- The cells of `Cell N` as points of `ℤ³`. -/
def cellIdx (N : ℤ) : Cell N ↪ (Fin 3 → ℤ) :=
  ⟨fun k i => (k i : ℤ), fun _ _ hab => funext fun i => Subtype.ext (congrFun hab i)⟩

/-- The cells `{-N, …, N}³`. -/
def capCells (N : ℤ) : Finset (Fin 3 → ℤ) := Finset.univ.map (cellIdx N)

/-- An explicit bound for the chart coordinates of a point with `‖p‖ ≤ T`. -/
def chartBound (h c T : ℝ) : ℝ := T / √h + (T ^ 2 + c ^ 2) / (2 * h)

/-- The number of cells per direction that covers `|ζᵢ| ≤ B`. -/
def gridN (M B : ℝ) : ℤ := ⌈B / M⌉ + 1

/-- The cells used at step `h`: enough to cover the chart image of `‖p‖ ≤ T`. -/
def gridCells (M h c T : ℝ) : Finset (Fin 3 → ℤ) := capCells (gridN M (chartBound h c T))

section Pullback

variable {M h c d r : ℝ} {O : E3 ≃ₗᵢ[ℝ] E3} {x₀ : E3}

theorem capGrid_cellIdx (N : ℤ) (k : Cell N) (z : E3) :
    capGrid M h c O x₀ d (cellIdx N k) z = gridChi M N k (chart h c (O (z + d • x₀))) := rfl

theorem sum_capCells (N : ℤ) (f : (Fin 3 → ℤ) → ℝ) :
    ∑ k ∈ capCells N, f k = ∑ k : Cell N, f (cellIdx N k) :=
  Finset.sum_map _ _ _

theorem continuous_capGrid (k : Fin 3 → ℤ) : Continuous (capGrid M h c O x₀ d k) := by
  unfold capGrid
  refine continuous_finsetProd _ fun i _ => contDiff_rho.continuous.comp
    ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp
      ((continuous_chart (h := h) (c := c)).comp
        (O.continuous.comp (continuous_id.add continuous_const)))).div_const M).sub
      continuous_const)

theorem abs_chart_le (hh : 0 < h) {T : ℝ} {p : E3} (hp : ‖p‖ ≤ T) (i : Fin 3) :
    |chart h c p i| ≤ chartBound h c T := by
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have hT : 0 ≤ T := (norm_nonneg _).trans hp
  have hc : ∀ j, |p j| ≤ T := fun j => by
    have := PiLp.norm_apply_le p j
    rw [Real.norm_eq_abs] at this
    exact this.trans hp
  have h1 : 0 ≤ (T ^ 2 + c ^ 2) / (2 * h) := by positivity
  have h2 : 0 ≤ T / √h := by positivity
  have hq : |(‖p‖ ^ 2 - c ^ 2) / (2 * h)| ≤ (T ^ 2 + c ^ 2) / (2 * h) := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * h)]
    gcongr
    have := pow_le_pow_left₀ (norm_nonneg _) hp 2
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg c, sq_nonneg ‖p‖]
  unfold chartBound
  fin_cases i
  · simp only [chart]
    change |p 0 / √h| ≤ _
    rw [abs_div, abs_of_pos hs]
    linarith [div_le_div_of_nonneg_right (hc 0) hs.le]
  · simp only [chart]
    change |p 1 / √h| ≤ _
    rw [abs_div, abs_of_pos hs]
    linarith [div_le_div_of_nonneg_right (hc 1) hs.le]
  · simp only [chart]
    change |(‖p‖ ^ 2 - c ^ 2) / (2 * h)| ≤ _
    linarith

theorem sum_gridChi_chart (hM : 0 < M) (hh : 0 < h) {T : ℝ} {p : E3} (hp : ‖p‖ ≤ T) :
    ∑ k : Cell (gridN M (chartBound h c T)), gridChi M _ k (chart h c p) ^ 2 = 1 := by
  refine sum_gridChi_sq_of fun i => ?_
  rw [abs_div, abs_of_pos hM, gridN]
  push_cast
  have := div_le_div_of_nonneg_right (abs_chart_le (c := c) hh hp i) hM.le
  linarith [Int.le_ceil (chartBound h c T / M)]

theorem norm_cap_le (hx : ‖x₀‖ = r) (hd : 0 ≤ d) {η : ℝ} {z : E3}
    (hz : z ∈ lensCap x₀ d r η) : ‖O (z + d • x₀)‖ ≤ (1 + d) * r := by
  rw [O.norm_map]
  have h2 := norm_add_le z (d • x₀)
  rw [norm_smul, hx, Real.norm_of_nonneg hd] at h2
  linarith [hz.1]

theorem scaled_capGrid_mul (k : Fin 3 → ℤ) (F : E3 → ℝ) (ζ : E3) :
    scaled h c (framed O x₀ d fun y => capGrid M h c O x₀ d k y * F y) ζ =
      (∏ i, rho (chart h c (unchart h c ζ) i / M - k i)) * scaled h c (framed O x₀ d F) ζ := by
  simp only [scaled, framed, capGrid, sub_add_cancel, LinearIsometryEquiv.apply_symm_apply]
  ring

theorem unchart_mem_of_scaled_ne {f : E3 → ℝ} {ζ : E3} (hf : scaled h c f ζ ≠ 0) :
    unchart h c ζ ∈ upper := by
  have h0 : unchart h c ζ 2 ≠ 0 := fun h0 => hf (by simp [scaled, h0])
  have h1 : 0 ≤ unchart h c ζ 2 := by simp [unchart]
  exact lt_of_le_of_ne h1 (Ne.symm h0)

/-- In the chart variable the pulled-back grid is the grid itself. -/
theorem scaled_capGrid_eq (hh : 0 < h) (N : ℤ) (k : Cell N) (F : E3 → ℝ) :
    (fun ζ => (scaled h c (framed O x₀ d fun y => capGrid M h c O x₀ d (cellIdx N k) y * F y) ζ :
      ℂ)) = fun ζ => (gridChi M N k ζ : ℂ) * (scaled h c (framed O x₀ d F) ζ : ℂ) := by
  funext ζ
  rw [scaled_capGrid_mul]
  by_cases hu : scaled h c (framed O x₀ d F) ζ = 0
  · simp [hu]
  · rw [chart_unchart hh (unchart_mem_of_scaled_ne hu)]
    rw [gridChi]
    push_cast
    rfl

/-- **The summing hypothesis `hsum` of `lensCapCoercivity_of_boxes`** for `N = capHalfNorm` and the
pulled-back grid, with `Cov = (1 + G / (2 √λ))²`, `G = √27 C_ρ / M`. -/
theorem capHalfNorm_le_sum {lam η ρ₁ : ℝ} (hl : 0 < lam) (hM : 0 < M) (hh : 0 < h) (hρ₁ : 0 < ρ₁)
    (hx : ‖x₀‖ = r) (hd : 0 ≤ d) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2)
    {F : E3 → ℝ} (hF : CapFn x₀ d r η F) :
    capHalfNorm lam O x₀ d c h F ≤ sumConst lam (gridG M) (gridG M) *
      ∑ k ∈ gridCells M h c ((1 + d) * r),
        capHalfNorm lam O x₀ d c h (fun y => capGrid M h c O x₀ d k y * F y) := by
  obtain ⟨hu1, hu2⟩ := scaled_cap_mem hF hh hρ₁ hx hd hlens c
  rw [gridCells, sum_capCells]
  unfold capHalfNorm
  simp only [scaled_capGrid_eq hh]
  refine chart_summing hl hM _ hu1 hu2 fun ζ hζ => ?_
  have hu : scaled h c (framed O x₀ d F) ζ ≠ 0 := fun h0 => hζ (by simp [h0])
  have hup := unchart_mem_of_scaled_ne hu
  have hFz : F (O.symm (unchart h c ζ) - d • x₀) ≠ 0 := fun h0 => hu (by simp [scaled, framed, h0])
  have hz : O.symm (unchart h c ζ) - d • x₀ ∈ lensCap x₀ d r η := by
    by_contra hc; exact hFz (hF.2.2 _ hc)
  have hn := norm_cap_le (O := O) hx hd hz
  rw [sub_add_cancel, LinearIsometryEquiv.apply_symm_apply] at hn
  have := sum_gridChi_chart (c := c) hM hh hn
  rwa [chart_unchart hh hup] at this

theorem sum_capGrid_sq_le (k : ℝ) (z : E3) :
    ∑ j ∈ gridCells M h c k, capGrid M h c O x₀ d j z ^ 2 ≤ 1 := by
  rw [gridCells, sum_capCells]
  exact sum_gridChi_sq_le _ _ _

theorem sum_capGrid_sq_cap (hM : 0 < M) (hh : 0 < h) (hx : ‖x₀‖ = r) (hd : 0 ≤ d) {η : ℝ} {z : E3}
    (hz : z ∈ lensCap x₀ d r η) :
    ∑ j ∈ gridCells M h c ((1 + d) * r), capGrid M h c O x₀ d j z ^ 2 = 1 := by
  rw [gridCells, sum_capCells]
  exact sum_gridChi_chart hM hh (norm_cap_le hx hd hz)

end Pullback

/-! ## The patching theorem with the grid -/

section Patch

variable {g : Form3D} {Dg : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {r₀ R r d η c₀ C M K lam : ℝ} {x₀ : E3}
  {O : E3 ≃ₗᵢ[ℝ] E3}

/-- **`LensCapCoercivity` from single-box bounds on the chart grid.** The norm is `capHalfNorm`,
the partition is the grid of side-`σ` cubes in the global cap chart, and the duality bound, the
summing bound and the partition hypotheses are discharged. The box bound, the defect bound and the
integrability remain hypotheses, with `ε ≤ c / Cov` and `Cov = (1 + G / (2 √λ))²`,
`G = √27 C_ρ / σ`. -/
theorem lensCapCoercivity_of_grid (hR : 0 < R) (hc₀ : 0 < c₀) (hC : 0 < C)
    (hM : 0 ≤ M) (hK0 : 0 ≤ K) (hconv : 3 / (2 * c₀) * M * R < 1)
    (hg : CollarMetricBounds g Dg r₀ R c₀ C M) (hK : DerivLipschitz Dg R K)
    (hl : 0 < lam) (hr : 0 < r) (hx : ‖x₀‖ = r) (hd : 0 < d) (hcη : 0 ≤ (1 + d) * r - η)
    (hlens : (1 - d ^ 2) * r ^ 2 < ((1 + d) * r - η) ^ 2)
    (hO : O x₀ = r • EuclideanSpace.single 2 1)
    {S B h₀ : ℝ} {W : ℝ → E3 → Dir → ℝ} (hh₀ : 0 < h₀) (hh₁ : h₀ ≤ 1)
    (hWB : ∀ h z w, |W h z w| ≤ B)
    (hWS : ∀ h ∈ Ioo 0 h₀, ∀ z ∈ lensCap x₀ d r η, ∀ w, W h z w ≠ 0 →
      inner ℝ (z + d • x₀) (launch g z w) ^ 2 ≤ S ^ 2 * h)
    {σ c ε : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hε : ε ≤ c / sumConst lam (gridG σ) (gridG σ))
    (hbox : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      ∀ k ∈ gridCells σ h ((1 + d) * r - η) ((1 + d) * r),
      c * capHalfNorm lam O x₀ d ((1 + d) * r - η) h
          (fun y => capGrid σ h ((1 + d) * r - η) O x₀ d k y * F y) ≤
        (h ^ 3)⁻¹ * capForm g Dg r₀ R x₀ d r η W h
          (fun y => capGrid σ h ((1 + d) * r - η) O x₀ d k y * F y))
    (hdef : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      (h ^ 3)⁻¹ * |capDefect g Dg r₀ R x₀ d r η W h
          (gridCells σ h ((1 + d) * r - η) ((1 + d) * r))
          (capGrid σ h ((1 + d) * r - η) O x₀ d) F| ≤
        ε * capHalfNorm lam O x₀ d ((1 + d) * r - η) h F)
    (hint : ∀ h ∈ Ioo 0 h₀, ∀ F, CapFn x₀ d r η F →
      PatchIntegrable g Dg r₀ R x₀ d r η W h (gridCells σ h ((1 + d) * r - η) ((1 + d) * r))
        (capGrid σ h ((1 + d) * r - η) O x₀ d) F) :
    LensCapCoercivity g Dg r₀ R x₀ d r η := by
  have hρ : 0 < (((1 + d) * r - η) ^ 2 - (1 - d ^ 2) * r ^ 2) / (2 * d * r) :=
    div_pos (sub_pos.2 hlens) (by positivity)
  have hCov : 0 < sumConst lam (gridG σ) (gridG σ) := by
    unfold sumConst; have := gridG_nonneg hσ; positivity
  set cc := (1 + d) * r - η
  let s : ℝ → Finset (Fin 3 → ℤ) := fun h => if 0 < h then gridCells σ h cc ((1 + d) * r) else {0}
  let χ : ℝ → (Fin 3 → ℤ) → E3 → ℝ := fun h =>
    if 0 < h then capGrid σ h cc O x₀ d else fun _ _ => 1
  have hs : ∀ h, 0 < h → s h = gridCells σ h cc ((1 + d) * r) := fun h hh => ite_eq_left hh
  have hχ : ∀ h, 0 < h → χ h = capGrid σ h cc O x₀ d := fun h hh => ite_eq_left hh
  refine lensCapCoercivity_of_boxes_capHalfNorm hR hc₀ hC hM hK0 hconv hg hK hl hr hx hd hcη hlens
    hO hh₀ hh₁ hWB hWS s χ (fun h j => ?_) (fun h x => ?_) (fun h x hx' => ?_) hc hCov hε
    (fun h hh F hF j hj => ?_) (fun h hh F hF => ?_) (fun h hh F hF => ?_) (fun h hh F hF => ?_)
  · by_cases hh : 0 < h
    · rw [hχ h hh]; exact (continuous_capGrid j).measurable
    · simp only [χ, ite_eq_right hh]; exact measurable_const
  · by_cases hh : 0 < h
    · rw [hs h hh, hχ h hh]; exact sum_capGrid_sq_le _ x
    · simp [s, χ, ite_eq_right hh]
  · by_cases hh : 0 < h
    · rw [hs h hh, hχ h hh]; exact sum_capGrid_sq_cap hσ hh hx hd.le hx'
    · simp [s, χ, ite_eq_right hh]
  · rw [hs h hh.1] at hj; rw [hχ h hh.1]; exact hbox h hh F hF j hj
  · rw [hs h hh.1, hχ h hh.1]; exact hdef h hh F hF
  · rw [hs h hh.1, hχ h hh.1]
    exact capHalfNorm_le_sum hl hσ hh.1 hρ hx hd.le
      (fun z hz => lens_third_coord hr hx hd hcη hO hz) hF
  · rw [hs h hh.1, hχ h hh.1]; exact hint h hh F hF

end Patch

end MathlibExt.Analysis.Scattering.GlobalCapSumming3D
