/-
Copyright (c) 2026 ChironTheCentaur. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ChironTheCentaur
-/
module

public import MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D

/-!
# The gauge step of nonlinear lens rigidity (BR-NL-2 part 3), piece G4: the field `gauge`

G3 (`exists_twoSidedGauge`) gives a map `f`, smooth on a thin annulus around `S_τ`, equal to the
identity on its outer half, and putting the carried metric in the `g₁`-normal gauge there. G4 turns
it into a global layer map. With `F = f - id` (zero on `‖z‖ ≥ τ`, so `DF = 0` on `S_τ`), a cut-off
`χ_c = β((‖z‖ - (τ - 2c))/c)` and `φ = χ_c • F` (zero off the annulus), `ψ = id + φ`. For `c`
small, `‖Dφ‖ ≤ ½` everywhere: on the blend layer `‖DF‖ ≤ δ` by continuity of `DF` at `S_τ`, and
`‖F z‖ ≤ 2cδ` by the mean value inequality along the radial segment to `S_τ`, so
`‖Dφ‖ ≤ δ + (B/c)(2cδ) = δ(1 + 2B)`, with `B` a bound for `β'`. No second derivative is needed.
Then `ψ` is a homeomorphism (`ApproximatesLinearOn.toHomeomorph`), smooth both ways
(`Homeomorph.contDiff_symm`, derivative `1 + Dφ`), fixes `‖z‖ ≥ τ`, and equals `f` on
`τ - c ≤ ‖z‖`, so the gauge identity of G3 passes to `Ψ ∘ ψ` on `τ - c/2 ≤ ‖z‖ ≤ τ`.

## Main results

* `exists_deriv_smoothTransition_le`: `|β'| ≤ B` everywhere.
* `exists_layerDiffeo_eq`: a smooth map on a thin annulus, the identity on its outer half, agrees
  with a global layer map `ψ : LayerDiffeo 𝔼 ∞ τ` on `τ - c ≤ ‖z‖` (inside the annulus).
* `gauge_field`: the field `gauge` of `NonlinearRigidityInputs`, statement verbatim.

No novelty is claimed.
-/

set_option autoImplicit false

open Set Metric Filter Topology
open scoped ContDiff NNReal

@[expose] public section

noncomputable section

namespace MathlibExt.Analysis.Scattering.NonlinearGaugeField3D

open MathlibExt.Analysis.Scattering.NonlinearLayerStripping3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.SphereNormalExpMap3D
open MathlibExt.Analysis.Scattering.LevelNormalField3D
open MathlibExt.Analysis.Scattering.NonlinearBoundaryRigiditySkeleton3D
open MathlibExt.Analysis.Scattering.NonlinearGaugeStep3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D (outerShell3D)

local notation "𝔼" => EuclideanSpace ℝ (Fin 3)

/-! ## The cut-off -/

/-- The derivative of `Real.smoothTransition` is bounded: it is continuous, and zero off `[0, 1]`
(the function is locally constant there). -/
theorem exists_deriv_smoothTransition_le :
    ∃ B : ℝ≥0, ∀ x : ℝ, ‖deriv Real.smoothTransition x‖ ≤ B := by
  have hcont : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨Real.toNNReal C, fun x => ?_⟩
  rcases lt_or_ge x 0 with hx | hx
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      exact Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [h.deriv_eq, deriv_const, norm_zero]; exact NNReal.coe_nonneg _
  rcases le_or_gt x 1 with hx1 | hx1
  · exact (hC x ⟨hx, hx1⟩).trans (Real.le_coe_toNNReal C)
  · have h : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hx1] with y hy
      exact Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [h.deriv_eq, deriv_const, norm_zero]; exact NNReal.coe_nonneg _

/-- The radial cut-off `χ z = β((‖z‖ - a)/c)` is `B/c`-Lipschitz. -/
theorem lipschitzWith_cutoff {B : ℝ≥0} (hB : ∀ x : ℝ, ‖deriv Real.smoothTransition x‖ ≤ B)
    {a c : ℝ} (hc : 0 < c) :
    LipschitzWith (B * Real.toNNReal c⁻¹)
      (fun z : 𝔼 => Real.smoothTransition ((‖z‖ - a) / c)) := by
  have hβ : LipschitzWith B Real.smoothTransition :=
    lipschitzWith_of_nnNorm_deriv_le
      ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp))
      fun x => by rw [← NNReal.coe_le_coe, coe_nnNorm]; exact hB x
  have hin : LipschitzWith (Real.toNNReal c⁻¹) (fun z : 𝔼 => (‖z‖ - a) / c) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos hc, sub_sub_sub_cancel_right, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le x y) (inv_nonneg.2 hc.le)
  exact hβ.comp hin

/-! ## A layer map from a map on a thin annulus -/

/-- **G4, analytic core.** A map `f`, smooth on the annulus `|‖z‖ - τ| < ε` and the identity on its
outer half `‖z‖ ≥ τ`, agrees on `τ - c ≤ ‖z‖` (inside the annulus) with a global `C^∞`
diffeomorphism `ψ` fixing `‖z‖ ≥ τ`, for some `0 < c < ε`. -/
theorem exists_layerDiffeo_eq {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) {f : 𝔼 → 𝔼}
    (hf : ContDiffOn ℝ ∞ f (annulus τ ε)) (hfix : ∀ z ∈ annulus τ ε, τ ≤ ‖z‖ → f z = z) :
    ∃ c > 0, c < ε ∧ ∃ ψ : LayerDiffeo 𝔼 ∞ τ,
      ∀ z ∈ annulus τ ε, τ - c ≤ ‖z‖ → ψ.toHomeomorph z = f z := by
  -- a thinner annulus `A` avoiding the origin
  set ε₁ := min ε τ with hε₁def
  have hε₁ : 0 < ε₁ := lt_min hε hτ
  set A := annulus τ ε₁ with hAdef
  have hAo : IsOpen A := isOpen_annulus τ ε₁
  have hAε : A ⊆ annulus τ ε := fun z hz =>
    show |‖z‖ - τ| < ε from lt_of_lt_of_le (show |‖z‖ - τ| < ε₁ from hz) (min_le_left _ _)
  have hA0 : ∀ z ∈ A, z ≠ 0 := fun z hz => ne_zero_of_mem_annulus (min_le_right ε τ) hz
  have memA : ∀ z : 𝔼, |‖z‖ - τ| < ε₁ → z ∈ A := fun z hz => hz
  -- `F = f - id`
  set F : 𝔼 → 𝔼 := fun z => f z - z with hFdef
  have hFs : ContDiffOn ℝ ∞ F A := (hf.mono hAε).sub contDiffOn_id
  have hF0 : ∀ z ∈ A, τ ≤ ‖z‖ → F z = 0 := fun z hz hzτ => by
    simp [hFdef, hfix z (hAε hz) hzτ]
  have hFd : ∀ z ∈ A, DifferentiableAt ℝ F z := fun z hz =>
    (hFs.contDiffAt (hAo.mem_nhds hz)).differentiableAt (by simp)
  have hDFc : ContinuousOn (fderiv ℝ F) A := hFs.continuousOn_fderiv_of_isOpen hAo (by simp)
  have hDFout : ∀ z ∈ A, τ < ‖z‖ → fderiv ℝ F z = 0 := by
    intro z hz hzτ
    have hO : IsOpen (A ∩ {w : 𝔼 | τ < ‖w‖}) :=
      hAo.inter (isOpen_lt continuous_const continuous_norm)
    rw [fderiv_eq_of_eqOn_open hO (f₂ := fun _ => (0 : 𝔼))
      (fun w hw => hF0 w hw.1 (le_of_lt hw.2)) ⟨hz, hzτ⟩]
    exact fderiv_const_apply _
  have hDF0 : ∀ z ∈ A, τ ≤ ‖z‖ → fderiv ℝ F z = 0 := by
    intro z hz hzτ
    rcases hzτ.lt_or_eq with h | h
    · exact hDFout z hz h
    · have hcont : ContinuousAt (fderiv ℝ F) z := hDFc.continuousAt (hAo.mem_nhds hz)
      have ht : Tendsto (fun t : ℝ => t • z) (𝓝[>] 1) (𝓝 z) := by
        have h1 : Tendsto (fun t : ℝ => t • z) (𝓝 1) (𝓝 ((1 : ℝ) • z)) :=
          (continuous_id.smul continuous_const).tendsto 1
        rw [one_smul] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      have hev : ∀ᶠ t in 𝓝[>] (1 : ℝ), (0 : 𝔼 →L[ℝ] 𝔼) = fderiv ℝ F (t • z) := by
        filter_upwards [self_mem_nhdsWithin, ht.eventually (hAo.mem_nhds hz)] with t ht1 htA
        have ht1' : (1 : ℝ) < t := ht1
        refine (hDFout _ htA ?_).symm
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), ← h]
        nlinarith
      exact tendsto_nhds_unique ((hcont.tendsto).comp ht) (tendsto_const_nhds.congr' hev)
  -- the bound `B` for `β'`, the target `δ` for `‖DF‖`
  obtain ⟨B, hB⟩ := exists_deriv_smoothTransition_le
  set δ : ℝ := 1 / (2 * (1 + 2 * (B : ℝ))) with hδdef
  have hBn : (0 : ℝ) ≤ B := B.2
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have hδB : δ * (1 + 2 * (B : ℝ)) = 1 / 2 := by rw [hδdef]; field_simp
  -- a thin annulus where `‖DF‖ < δ`
  have hUo : IsOpen (A ∩ fderiv ℝ F ⁻¹' ball 0 δ) := hDFc.isOpen_inter_preimage hAo isOpen_ball
  have hSU : sphere (0 : 𝔼) τ ⊆ A ∩ fderiv ℝ F ⁻¹' ball 0 δ := by
    intro z hz
    have hzn : ‖z‖ = τ := by simpa using hz
    have hzA : z ∈ A := memA z (by rw [hzn, sub_self, abs_zero]; exact hε₁)
    refine ⟨hzA, ?_⟩
    change fderiv ℝ F z ∈ ball 0 δ
    rw [hDF0 z hzA hzn.ge]; exact mem_ball_self hδ
  obtain ⟨η, hη, hηU⟩ := exists_annulus_subset hτ hUo hSU
  -- the blend width `c`
  set c := min η ε₁ / 4 with hcdef
  have hc : 0 < c := by rw [hcdef]; exact div_pos (lt_min hη hε₁) (by norm_num)
  have hcη : 2 * c < η := by
    rw [hcdef]; linarith [min_le_left η ε₁, lt_min hη hε₁]
  have hcε₁ : 2 * c < ε₁ := by
    rw [hcdef]; linarith [min_le_right η ε₁, lt_min hη hε₁]
  have hcε : c < ε := by linarith [min_le_left ε τ]
  have memAη : ∀ z : 𝔼, τ - 2 * c ≤ ‖z‖ → ‖z‖ ≤ τ → z ∈ annulus τ η := fun z h1 h2 =>
    show |‖z‖ - τ| < η by rw [abs_of_nonpos (by linarith)]; linarith
  have memA' : ∀ z : 𝔼, τ - 2 * c ≤ ‖z‖ → ‖z‖ ≤ τ → z ∈ A := fun z h1 h2 =>
    memA z (by rw [abs_of_nonpos (by linarith)]; linarith)
  -- the cut-off and `φ`
  set χ : 𝔼 → ℝ := fun z => Real.smoothTransition ((‖z‖ - (τ - 2 * c)) / c) with hχdef
  set φ : 𝔼 → 𝔼 := A.indicator (fun z => χ z • F z) with hφdef
  have hχ0 : ∀ z : 𝔼, ‖z‖ ≤ τ - 2 * c → χ z = 0 := fun z hz =>
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hc.le)
  have hχ1 : ∀ z : 𝔼, τ - c ≤ ‖z‖ → χ z = 1 := fun z hz =>
    Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hc]; linarith)
  have hφin : ∀ z : 𝔼, ‖z‖ ≤ τ - 2 * c → φ z = 0 := by
    intro z hz
    by_cases hzA : z ∈ A
    · rw [hφdef, indicator_of_mem hzA, hχ0 z hz, zero_smul]
    · rw [hφdef, indicator_of_notMem hzA]
  have hφout : ∀ z : 𝔼, τ ≤ ‖z‖ → φ z = 0 := by
    intro z hz
    by_cases hzA : z ∈ A
    · rw [hφdef, indicator_of_mem hzA, hF0 z hzA hz, smul_zero]
    · rw [hφdef, indicator_of_notMem hzA]
  have hφeq : ∀ z ∈ A, τ - c ≤ ‖z‖ → φ z = F z := fun z hzA hz => by
    rw [hφdef, indicator_of_mem hzA, hχ1 z hz, one_smul]
  have hχd : ∀ z ∈ A, ContDiffAt ℝ ∞ χ z := fun z hz =>
    (Real.smoothTransition.contDiff (n := ⊤)).contDiffAt.comp z
      (((contDiffAt_norm ℝ (hA0 z hz)).sub contDiffAt_const).div_const c)
  have hφA : ∀ z ∈ A, φ =ᶠ[𝓝 z] fun w => χ w • F w := fun z hz => by
    filter_upwards [hAo.mem_nhds hz] with w hw
    rw [hφdef, indicator_of_mem hw]
  have hφlow : ∀ z : 𝔼, ‖z‖ < τ - 2 * c → φ =ᶠ[𝓝 z] fun _ => (0 : 𝔼) := fun z hz => by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    exact hφin w (le_of_lt hw)
  have hφhigh : ∀ z : 𝔼, τ < ‖z‖ → φ =ᶠ[𝓝 z] fun _ => (0 : 𝔼) := fun z hz => by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    exact hφout w (le_of_lt hw)
  -- `φ` is smooth
  have hφs : ContDiff ℝ ∞ φ := by
    refine contDiff_iff_contDiffAt.2 fun z => ?_
    by_cases hzA : z ∈ A
    · exact ((hχd z hzA).smul (hFs.contDiffAt (hAo.mem_nhds hzA))).congr_of_eventuallyEq
        (hφA z hzA)
    · have hz : ε₁ ≤ |‖z‖ - τ| := not_lt.1 hzA
      rcases le_abs'.1 hz with h | h
      · exact contDiffAt_const.congr_of_eventuallyEq (hφlow z (by linarith))
      · exact contDiffAt_const.congr_of_eventuallyEq (hφhigh z (by linarith))
  have hφd : Differentiable ℝ φ := hφs.differentiable (by simp)
  -- `‖Dφ‖ ≤ 1/2`
  have hbound : ∀ z : 𝔼, ‖fderiv ℝ φ z‖ ≤ 1 / 2 := by
    intro z
    rcases lt_or_ge ‖z‖ (τ - 2 * c) with hlo | hlo
    · rw [(hφlow z hlo).fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
    rcases lt_or_ge τ ‖z‖ with hhi | hhi
    · rw [(hφhigh z hhi).fderiv_eq, fderiv_const_apply, norm_zero]; norm_num
    have hzA := memA' z hlo hhi
    have hz0 := hA0 z hzA
    have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
    have hDFz : ‖fderiv ℝ F z‖ ≤ δ := le_of_lt (mem_ball_zero_iff.1 (hηU (memAη z hlo hhi)).2)
    -- the mean value bound `‖F z‖ ≤ δ (τ - ‖z‖)` along the radial segment to `S_τ`
    set y : 𝔼 := (τ / ‖z‖) • z with hydef
    have hyn : ‖y‖ = τ := by
      rw [hydef, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hτ hzn)]; field_simp
    have hseg : ∀ w ∈ segment ℝ z y, τ - 2 * c ≤ ‖w‖ ∧ ‖w‖ ≤ τ := by
      rintro w ⟨a, b, ha, hb, hab, rfl⟩
      have hw : a • z + b • y = (a + b * (τ / ‖z‖)) • z := by
        rw [hydef, smul_smul, add_smul]
      have hpos : 0 ≤ a + b * (τ / ‖z‖) := by positivity
      have hn : ‖a • z + b • y‖ = a * ‖z‖ + b * τ := by
        rw [hw, norm_smul, Real.norm_eq_abs, abs_of_nonneg hpos, add_mul, mul_assoc,
          div_mul_cancel₀ _ hzn.ne']
      rw [hn]
      constructor <;> nlinarith
    have hFz : ‖F z‖ ≤ δ * (2 * c) := by
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := F) (s := segment ℝ z y) (C := δ)
        (fun w hw => hFd w (memA' w (hseg w hw).1 (hseg w hw).2))
        (fun w hw => le_of_lt (mem_ball_zero_iff.1
          (hηU (memAη w (hseg w hw).1 (hseg w hw).2)).2))
        (convex_segment z y) (left_mem_segment ℝ z y) (right_mem_segment ℝ z y)
      have hFy : F y = 0 := hF0 y (memA' y (by rw [hyn]; linarith) hyn.le) hyn.ge
      have hyz : ‖y - z‖ = τ - ‖z‖ := by
        have : y - z = (τ / ‖z‖ - 1) • z := by rw [hydef, sub_smul, one_smul]
        rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg, sub_mul,
          div_mul_cancel₀ _ hzn.ne', one_mul]
        rw [sub_nonneg, le_div_iff₀ hzn, one_mul]; exact hhi
      rw [hFy, zero_sub, norm_neg, hyz] at hmv
      calc ‖F z‖ ≤ δ * (τ - ‖z‖) := hmv
        _ ≤ δ * (2 * c) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
    have hχz : ‖χ z‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.smoothTransition.nonneg _)]
      exact Real.smoothTransition.le_one _
    have hDχ : ‖fderiv ℝ χ z‖ ≤ B * c⁻¹ := by
      have := norm_fderiv_le_of_lipschitz ℝ (x₀ := z) (lipschitzWith_cutoff hB (a := τ - 2 * c) hc)
      simpa [Real.coe_toNNReal _ (inv_nonneg.2 hc.le)] using this
    rw [(hφA z hzA).fderiv_eq, fderiv_fun_smul ((hχd z hzA).differentiableAt (by simp)) (hFd z hzA)]
    calc ‖χ z • fderiv ℝ F z + (fderiv ℝ χ z).smulRight (F z)‖
        ≤ ‖χ z‖ * ‖fderiv ℝ F z‖ + ‖fderiv ℝ χ z‖ * ‖F z‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ 1 * δ + (B * c⁻¹) * (δ * (2 * c)) := by
          gcongr
      _ = δ * (1 + 2 * (B : ℝ)) := by field_simp
      _ = 1 / 2 := hδB
  -- `ψ = id + φ` is a diffeomorphism
  have hlip : LipschitzWith (1 / 2) φ := lipschitzWith_of_nnNorm_fderiv_le hφd fun z => by
    rw [← NNReal.coe_le_coe, coe_nnNorm]; push_cast; exact hbound z
  set ψf : 𝔼 → 𝔼 := fun z => z + φ z with hψfdef
  have hAL : ApproximatesLinearOn ψf
      ((ContinuousLinearEquiv.refl ℝ 𝔼 : 𝔼 ≃L[ℝ] 𝔼) : 𝔼 →L[ℝ] 𝔼) univ (1 / 2) := by
    intro x _ y _
    have : ψf x - ψf y - ((ContinuousLinearEquiv.refl ℝ 𝔼 : 𝔼 ≃L[ℝ] 𝔼) : 𝔼 →L[ℝ] 𝔼) (x - y) =
        φ x - φ y := by
      simp only [hψfdef, ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]; abel
    rw [this, ← dist_eq_norm, ← dist_eq_norm]
    exact hlip.dist_le_mul x y
  have hcN : Subsingleton 𝔼 ∨
      (1 / 2 : ℝ≥0) < ‖(((ContinuousLinearEquiv.refl ℝ 𝔼).symm : 𝔼 ≃L[ℝ] 𝔼) : 𝔼 →L[ℝ] 𝔼)‖₊⁻¹ := by
    right
    rw [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.coe_refl,
      ContinuousLinearMap.nnNorm_id, inv_one]
    rw [← NNReal.coe_lt_coe]; push_cast; norm_num
  set hom : 𝔼 ≃ₜ 𝔼 := hAL.toHomeomorph ψf hcN with hhomdef
  have hhom : ∀ z, hom z = ψf z := fun _ => rfl
  have hψs : ContDiff ℝ ∞ ψf := contDiff_id.add hφs
  have hinj : ∀ z, Function.Injective (ContinuousLinearMap.id ℝ 𝔼 + fderiv ℝ φ z) := by
    intro z u v huv
    have h0 : (u - v) + fderiv ℝ φ z (u - v) = 0 := by
      change u + fderiv ℝ φ z u = v + fderiv ℝ φ z v at huv
      rw [map_sub, show u - v + (fderiv ℝ φ z u - fderiv ℝ φ z v) =
        (u + fderiv ℝ φ z u) - (v + fderiv ℝ φ z v) by abel, huv, sub_self]
    have e : u - v = -(fderiv ℝ φ z (u - v)) := eq_neg_of_add_eq_zero_left h0
    have hle : ‖u - v‖ ≤ 1 / 2 * ‖u - v‖ :=
      calc ‖u - v‖ = ‖fderiv ℝ φ z (u - v)‖ := by
            conv_lhs => rw [e]
            exact norm_neg _
        _ ≤ ‖fderiv ℝ φ z‖ * ‖u - v‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 / 2 * ‖u - v‖ := mul_le_mul_of_nonneg_right (hbound z) (norm_nonneg _)
    have h00 : ‖u - v‖ = 0 := by linarith [norm_nonneg (u - v)]
    exact sub_eq_zero.1 (norm_eq_zero.1 h00)
  have hderiv : ∀ z, HasFDerivAt hom
      (((LinearEquiv.ofInjectiveEndo
        ((ContinuousLinearMap.id ℝ 𝔼 + fderiv ℝ φ z : 𝔼 →L[ℝ] 𝔼) : 𝔼 →ₗ[ℝ] 𝔼)
          (hinj z)).toContinuousLinearEquiv : 𝔼 ≃L[ℝ] 𝔼) : 𝔼 →L[ℝ] 𝔼) z := by
    intro z
    have h1 : HasFDerivAt ψf (ContinuousLinearMap.id ℝ 𝔼 + fderiv ℝ φ z) z :=
      (hasFDerivAt_id z).add (hφd z).hasFDerivAt
    refine (h1.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall hhom)
    ext v
    rfl
  refine ⟨c, hc, hcε, ⟨hom, hψs, hom.contDiff_symm hderiv hψs, fun z hz => ?_⟩, ?_⟩
  · rw [hhom, hψfdef]; simp only [hφout z hz, add_zero]
  · intro z hz hzc
    rw [hhom, hψfdef]
    simp only
    rcases le_or_gt τ ‖z‖ with h | h
    · rw [hφout z h, add_zero, hfix z hz h]
    · have hzA : z ∈ A := memA z (by rw [abs_of_neg (by linarith)]; linarith)
      rw [hφeq z hzA hzc]; exact add_sub_cancel z (f z)

/-! ## The field -/

variable {g₁ g₂ : Form3D} {Dg₁ Dg₂ : DForm3D} {r₀ R : ℝ}

/-- **The field `gauge` of `NonlinearRigidityInputs` (BR-NL-2 part 3, G4)**, statement verbatim:
at a level `τ ∈ (r₀, R]` with a level map `Ψ`, a layer map `ψ` fixing `‖z‖ ≥ τ`, mapping the collar
`τ - c ≤ ‖z‖ ≤ R` into the source of `Ψ`, puts the carried metric of `Ψ ∘ ψ` in the `g₁`-normal
gauge on `τ - c/2 ≤ ‖z‖ ≤ τ`. -/
theorem gauge_field : PairHyp g₁ Dg₁ g₂ Dg₂ r₀ R →
    ∀ ψ₀ : ShellEmbedding R R, GoodFirstGauge g₁ g₂ ψ₀ →
    ∀ τ (hτ : τ ∈ Ioc r₀ R) (Ψ : ShellEmbedding τ R), IsLevelMap g₁ g₂ ψ₀ τ Ψ →
    ∃ c > 0, ∃ ψ : LayerDiffeo 𝔼 ∞ τ,
      ∃ h : (∀ z ∈ outerShell3D (τ - c) R, ψ.toHomeomorph z ∈ Ψ.source),
        NormalGauged g₁ (carried g₁ g₂ (Ψ.comp ψ hτ.2 h)) (normalField g₁ τ) τ c := by
  intro H ψ₀ _ τ hτ Ψ hL
  have hτ0 : 0 < τ := H.pos.trans hτ.1
  obtain ⟨ε, hε, f, hfs, hfix, -, hmaps, hgauge⟩ := exists_twoSidedGauge H hτ hL
  obtain ⟨c, hc, hcε, ψ, hψf⟩ := exists_layerDiffeo_eq hτ0 hε hfs hfix
  have memAε : ∀ z : 𝔼, τ - c ≤ ‖z‖ → ‖z‖ ≤ τ → z ∈ annulus τ ε := fun z h1 h2 =>
    show |‖z‖ - τ| < ε by rw [abs_of_nonpos (by linarith)]; linarith
  have h : ∀ z ∈ outerShell3D (τ - c) R, ψ.toHomeomorph z ∈ Ψ.source := by
    intro z hz
    rcases le_or_gt τ ‖z‖ with h' | h'
    · rw [ψ.fix z h']; exact Ψ.shell_subset ⟨h', hz.2⟩
    · have hzA := memAε z hz.1 h'.le
      rw [hψf z hzA hz.1]; exact hmaps hzA
  refine ⟨c, hc, ψ, h, fun z hz w => ?_⟩
  have hz1 : τ - c / 2 ≤ ‖z‖ := hz.1
  have hz2 : ‖z‖ ≤ τ := hz.2
  have hzA := memAε z (by linarith) hz2
  have hψz : ψ.toHomeomorph z ∈ Ψ.source := h z ⟨by linarith, hz2.trans hτ.2⟩
  -- `ψ = f` on an open set around `z`, so `ψ^*` and `f^*` agree at `z`
  set O : Set 𝔼 := annulus τ ε ∩ {w | τ - c < ‖w‖} with hOdef
  have hO : IsOpen O := (isOpen_annulus τ ε).inter (isOpen_lt continuous_const continuous_norm)
  have hzO : z ∈ O := ⟨hzA, show τ - c < ‖z‖ by linarith⟩
  have hEq : EqOn (ψ.toHomeomorph : 𝔼 → 𝔼) f O := fun w hw => hψf w hw.1 (le_of_lt hw.2)
  have hD := fderiv_eq_of_eqOn_open hO hEq hzO
  have hpull : pull ψ.toHomeomorph (carried g₁ g₂ Ψ) z = pull f (carried g₁ g₂ Ψ) z := by
    ext u v; simp only [pull_apply, hD, hψf z hzA (by linarith)]
  rw [sub_apply, sub_apply,
    carried_comp_eq hτ0 Ψ ψ hτ.2 h hψz, hpull, hgauge z hzA w, sub_self]

end MathlibExt.Analysis.Scattering.NonlinearGaugeField3D
