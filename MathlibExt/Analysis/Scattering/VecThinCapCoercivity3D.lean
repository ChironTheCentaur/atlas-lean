/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
public import MathlibExt.Analysis.Scattering.ThinCapCoercivity3D
public import MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D

/-!
# The assembly of the curved vector thin-cap estimate (`BR-13c`, `V4`)

The vector analogue of #1615's `lensCapCoercivity_of_pieces`. On a chart cap, the hybrid form of
`VecThinCapHybrid3D` is a sum over entries `(i, j)` and sheets `b` of kernel forms with amplitudes
`A b i j · J` (`HybridKernelForm`). Each amplitude is `δᵢⱼ` on the diagonal, so each entry splits
into `δᵢⱼ` times the Euclidean two-sheet form and two difference forms. In the chart of the cap the
difference kernels decay with a small constant (`A4`, one call for `a = 1` and one for `a = 0`), so
each difference form is at most a small multiple of `h³ (N_h(Fᵢ) + N_h(Fⱼ))` (`A1`, for two
functions). The Euclidean form of each component is at least `κ h³ N_h(Fᵢ)`, with `κ` the same for
all thin caps (`ThinCapCoercivity3D.exists_kernel_lower_unif`). #1629's vector duality turns the
bound by `Σᵢ N_h(Fᵢ)` into `HybridCoercivity`.

The slope cut-off is chosen in the proof: the Euclidean lower bound holds for the cut-off of
`exists_cutoff_symbol`, whose symbol is positive. So the kernel form is asked of a family of launch
weights `L χ`, one for every slope cut, which is what `V2` gives with `L χ = normL … χ …`.

## Main results

* `ampBounds_mul`: amplitude bounds for a product.
* `integral_diff_kernel₂`: #1615's `integral_diff_kernel` for two functions on the cap.
* `sub_abs_le_integral_add`: splitting a form without integrability of the first part.
* `hybridCoercivity_of_kernelForm`: `A4`, a `GoodMetric`, a family of bounded launch weights
  supported where `metricWeight` is, and the kernel form with `A4`-type amplitudes give the hybrid
  estimate on every thin enough chart cap.
* `v4 : V4Statement`. `A1` is not used: it is proved (`ThinCapDefs3D.a1`), and its constant is
  taken from there.

## Scope

Only the assembly. The kernel form (`V2`), the amplitude bounds (`V1`) and the bounds of the launch
weight are hypotheses here.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120, doi:10.1007/s00222-015-0631-7.
-/

@[expose] public section

open MeasureTheory Set Filter Metric Real
open scoped Topology ContDiff FourierTransform
open MathlibExt.Analysis.Scattering.NonRadialMetricGeodesicVariation3D
open MathlibExt.Analysis.Scattering.NonlinearPseudolinearizationCollar3D hiding E3
open MathlibExt.Analysis.Scattering.CurvedGrazingGeodesicExistencePicard3D
open MathlibExt.Analysis.Scattering.OuterShellLocalToGlobalLayerPeeling3D
open MathlibExt.Analysis.Scattering.OuterShellBoundaryRigidityConditional3D
open MathlibExt.Analysis.Scattering.TwoSidedGrazingFlowRegularity3D
open MathlibExt.Analysis.Scattering.GeodesicFlowC2Dependence3D
open MathlibExt.Analysis.Scattering.CurvedNoReturnChords3D
open MathlibExt.Analysis.Scattering.GeodesicExpMapKernelSplit3D
open MathlibExt.Analysis.Scattering.GeodesicKernelDiagonalSplit3D
open MathlibExt.Analysis.Scattering.NonConformalMetricFlowShooting3D
open MathlibExt.Analysis.Scattering.UVLensCapArtificialBoundary3D
open MathlibExt.Analysis.Scattering.LensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.LaunchFormL2Localization3D
open MathlibExt.Analysis.Scattering.FlatCapLineForm3D
open MathlibExt.Analysis.Scattering.FlatCapRescalingToLaunchOp3D
open MathlibExt.Analysis.Scattering.FlatCapSymbol3D
open MathlibExt.Analysis.Scattering.FlatCapCoercivity3D
open MathlibExt.Analysis.Scattering.GlobalCapBoxPatching3D
open MathlibExt.Analysis.Scattering.GlobalCapDuality3D
open MathlibExt.Analysis.Scattering.FlatCapFormBound3D
open MathlibExt.Analysis.Scattering.DecayKernelHalfSobolev3D
open MathlibExt.Analysis.Scattering.ThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecLensCapCarlemanInjectivity3D
open MathlibExt.Analysis.Scattering.VecThinCapDefs3D
open MathlibExt.Analysis.Scattering.VecThinCapHybrid3D
open MathlibExt.Analysis.Scattering.ThinCapCoercivity3D (capPt integral_cap_chart
  integrable_cap_chart ae_capPt lensCap_mono exists_lensCap_subset_ball slopeCut_of_gaussProfile
  integrable_sheetKer_flat capK_eq_sheetKer)
open MathlibExt.Analysis.Scattering.FlatCapFormBoundUniform3D (exists_vec_cap_duality
  vec_dual_of_primal)

noncomputable section

namespace MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D

/-! ## Amplitudes -/

/-- Amplitude bounds for a product: on the smaller ball, `J J'` is `C¹` off the diagonal, equal
to `a a'` on it, with a constant built from bounds `α ≥ |a|`, `α' ≥ |a'|`. -/
theorem ampBounds_mul {x₁ : E3} {ρ ρ' C C' a a' α α' : ℝ} {J J' : E3 × E3 → ℝ}
    (hJ : AmpBounds x₁ ρ C a J) (hJ' : AmpBounds x₁ ρ' C' a' J') (hC : 0 ≤ C) (hC' : 0 ≤ C')
    (hα : |a| ≤ α) (hα' : |a'| ≤ α') :
    AmpBounds x₁ (min ρ ρ') ((α + 2 * C * ρ) * C' + (α' + 2 * C' * ρ') * C) (a * a')
      (fun q => J q * J' q) := by
  have hb : ∀ {r : ℝ} {p : E3 × E3}, p.1 ∈ ball x₁ r → p.2 ∈ ball x₁ r →
      ‖p.2 - p.1‖ ≤ 2 * r := by
    intro r p h1 h2
    rw [mem_ball_iff_norm] at h1 h2
    calc ‖p.2 - p.1‖ = ‖(p.2 - x₁) - (p.1 - x₁)‖ := by congr 1; abel
      _ ≤ ‖p.2 - x₁‖ + ‖p.1 - x₁‖ := norm_sub_le _ _
      _ ≤ 2 * r := by linarith
  have hr0 : ∀ {r : ℝ} {z : E3}, z ∈ ball x₁ r → 0 ≤ r := fun hz =>
    (dist_nonneg).trans (mem_ball.1 hz).le
  have hJb : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ → p.2 ∈ ball x₁ ρ → |J p| ≤ α + 2 * C * ρ := by
    intro p h1 h2
    have k1 := hJ.sub_le p h1 h2
    have k2 := hb h1 h2
    calc |J p| = |(J p - a) + a| := by ring_nf
      _ ≤ |J p - a| + |a| := abs_add_le _ _
      _ ≤ C * (2 * ρ) + α := add_le_add (k1.trans (mul_le_mul_of_nonneg_left k2 hC)) hα
      _ = _ := by ring
  have hJb' : ∀ p : E3 × E3, p.1 ∈ ball x₁ ρ' → p.2 ∈ ball x₁ ρ' →
      |J' p| ≤ α' + 2 * C' * ρ' := by
    intro p h1 h2
    have k1 := hJ'.sub_le p h1 h2
    have k2 := hb h1 h2
    calc |J' p| = |(J' p - a') + a'| := by ring_nf
      _ ≤ |J' p - a'| + |a'| := abs_add_le _ _
      _ ≤ C' * (2 * ρ') + α' := add_le_add (k1.trans (mul_le_mul_of_nonneg_left k2 hC')) hα'
      _ = _ := by ring
  have bl : ∀ {z : E3}, z ∈ ball x₁ (min ρ ρ') → z ∈ ball x₁ ρ := fun hz =>
    ball_subset_ball (min_le_left _ _) hz
  have br : ∀ {z : E3}, z ∈ ball x₁ (min ρ ρ') → z ∈ ball x₁ ρ' := fun hz =>
    ball_subset_ball (min_le_right _ _) hz
  refine ⟨fun p h1 h2 hne => ?_, fun p h1 h2 => ?_, fun p h1 h2 hne => ?_⟩
  · exact (hJ.smooth p (bl h1) (bl h2) hne).mul (hJ'.smooth p (br h1) (br h2) hne)
  · have k1 := hJ.sub_le p (bl h1) (bl h2)
    have k2 := hJ'.sub_le p (br h1) (br h2)
    have k3 := hJb' p (br h1) (br h2)
    have hu : 0 ≤ ‖p.2 - p.1‖ := norm_nonneg _
    have hρ0 : 0 ≤ ρ := hr0 (bl h1)
    have hα0 : 0 ≤ α := (abs_nonneg _).trans hα
    calc |J p * J' p - a * a'| = |(J p - a) * J' p + a * (J' p - a')| := by ring_nf
      _ ≤ |J p - a| * |J' p| + |a| * |J' p - a'| := by
          rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      _ ≤ (C * ‖p.2 - p.1‖) * (α' + 2 * C' * ρ') + α * (C' * ‖p.2 - p.1‖) :=
          add_le_add (mul_le_mul k1 k3 (abs_nonneg _) (mul_nonneg hC hu))
            (mul_le_mul hα k2 (abs_nonneg _) hα0)
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hC hρ0) hC') hu]
  · have d1 := (hJ.smooth p (bl h1) (bl h2) hne).differentiableAt one_ne_zero
    have d2 := (hJ'.smooth p (br h1) (br h2) hne).differentiableAt one_ne_zero
    rw [fderiv_fun_mul d1 d2]
    have k1 := hJb p (bl h1) (bl h2)
    have k2 := hJb' p (br h1) (br h2)
    calc ‖J p • fderiv ℝ J' p + J' p • fderiv ℝ J p‖
        ≤ ‖J p • fderiv ℝ J' p‖ + ‖J' p • fderiv ℝ J p‖ := norm_add_le _ _
      _ = |J p| * ‖fderiv ℝ J' p‖ + |J' p| * ‖fderiv ℝ J p‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ _ := add_le_add
          (mul_le_mul k1 (hJ'.deriv_le p (br h1) (br h2) hne) (norm_nonneg _)
            ((abs_nonneg _).trans k1))
          (mul_le_mul k2 (hJ.deriv_le p (bl h1) (bl h2) hne) (norm_nonneg _)
            ((abs_nonneg _).trans k2))

/-! ## Difference forms of two functions -/

section Chart

variable {h d r η ρ₁ : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3} {F F' : E3 → ℝ}

/-- **#1615's `integral_diff_kernel` for two functions.** If `h e^{(D(z)-D(y))/h} E(z, y)` is `k`
in the chart, and `k` decays with constant `A`, the form of `E` between `F` and `F'` is at most
`C A h³ (N_h(F) + N_h(F'))`. -/
theorem integral_diff_kernel₂ {lam a C A : ℝ} {k : E3 × E3 → ℝ} {E : E3 → E3 → ℝ}
    (hC : ∀ (k : E3 × E3 → ℝ) (A : ℝ), RateKernel a k A → ∀ u v : E3 → ℝ, Integrable u →
      MemLp u 2 → Integrable v → MemLp v 2 → Integrable (fun p : E3 × E3 => k p * (u p.1 * v p.2)) ∧
        |∫ p : E3 × E3, k p * (u p.1 * v p.2)| ≤ C * A * (halfNorm lam u + halfNorm lam v))
    (hk : RateKernel a k A) (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hF : CapFn x₀ d r η F) (hF' : CapFn x₀ d r η F')
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2)
    (hE : ∀ z ∈ lensCap x₀ d r η, ∀ y ∈ lensCap x₀ d r η, z ≠ y →
      h * rexp ((capDepth x₀ d r η z - capDepth x₀ d r η y) / h) * E z y =
        k (capPt O x₀ d ((1 + d) * r - η) h z, capPt O x₀ d ((1 + d) * r - η) h y)) :
    (∀ᵐ z, F z ≠ 0 → Integrable fun y => E z y * F' y) ∧
      Integrable (fun z => rexp (2 * capDepth x₀ d r η z / h) * F z * ∫ y, E z y * F' y) ∧
      |∫ z, rexp (2 * capDepth x₀ d r η z / h) * F z * ∫ y, E z y * F' y| ≤
        C * A * h ^ 3 * (capHalfNorm lam O x₀ d ((1 + d) * r - η) h F +
          capHalfNorm lam O x₀ d ((1 + d) * r - η) h F') := by
  set c := (1 + d) * r - η with hc
  set D := capDepth x₀ d r η
  set X := capPt O x₀ d c h
  set u := scaled h c (framed O x₀ d F) with hu
  set v := scaled h c (framed O x₀ d F') with hv
  obtain ⟨hu1, hu2⟩ := scaled_cap_mem hF hh hρ₁ hx hd hlens c
  obtain ⟨hv1, hv2⟩ := scaled_cap_mem hF' hh hρ₁ hx hd hlens c
  have hu1' : Integrable u := by simpa using hu1.re
  have hu2' : MemLp u 2 := by simpa using hu2.re
  have hv1' : Integrable v := by simpa using hv1.re
  have hv2' : MemLp v 2 := by simpa using hv2.re
  obtain ⟨hi, hb⟩ := hC k A hk u v hu1' hu2' hv1' hv2'
  have hcap : ∀ z, F z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra h0; exact hz (hF.2.2 z h0)
  have hcap' : ∀ z, F' z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra h0; exact hz (hF'.2.2 z h0)
  have hpt : ∀ z, F z ≠ 0 → (fun y => E z y * F' y) =ᵐ[volume] fun y =>
      (h⁻¹ * rexp (-(D z / h))) * (rexp (D y / h) * F' y * k (X z, X y)) := fun z hz => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton z)] with y hy
    by_cases hFy : F' y = 0
    · simp [hFy]
    · have hzy : z ≠ y := fun h0 => hy (by simp [h0])
      rw [← hE z (hcap z hz) y (hcap' y hFy) hzy]
      have e1 : rexp (-(D z / h)) * rexp (D y / h) * rexp ((D z - D y) / h) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
      have hne := hh.ne'
      calc E z y * F' y = (h⁻¹ * h) * 1 * (E z y * F' y) := by rw [inv_mul_cancel₀ hne]; ring
        _ = _ := by rw [← e1]; ring
  have hin : ∀ᵐ ζ, u ζ ≠ 0 → Integrable fun ζ' => v ζ' * k (ζ, ζ') := by
    filter_upwards [hi.prod_right_ae] with ζ hζ h0
    refine (hζ.const_mul (u ζ)⁻¹).congr (Eventually.of_forall fun ζ' => ?_)
    simp only
    field_simp
  have hune : ∀ z, F z ≠ 0 → u (X z) ≠ 0 := fun z hz => by
    have h1 : O (z + d • x₀) ∈ upper := hρ₁.trans_le (hlens z (hcap z hz))
    have h2 : 0 < O (z + d • x₀) 2 := h1
    change scaled h c (framed O x₀ d F) (chart h c (O (z + d • x₀))) ≠ 0
    rw [scaled_chart hh h1, framed, O.symm_apply_apply, add_sub_cancel_right]
    positivity
  set H : E3 → ℝ := fun ζ => ∫ ζ', v ζ' * k (ζ, ζ') with hH
  have hS : ∀ z, rexp (2 * D z / h) * F z * ∫ y, E z y * F' y =
      h * (rexp (D z / h) * F z * H (X z)) := fun z => by
    by_cases hz : F z = 0
    · simp [hz]
    · rw [integral_congr_ae (hpt z hz), integral_const_mul,
        integral_cap_chart hh hρ₁ hF' hlens fun ζ' => k (X z, ζ')]
      have e2 : rexp (2 * D z / h) * rexp (-(D z / h)) = rexp (D z / h) := by
        rw [← Real.exp_add]; congr 1; ring
      have hne := hh.ne'
      calc _ = (rexp (2 * D z / h) * rexp (-(D z / h))) * (h⁻¹ * h) * h * F z * H (X z) := by ring
        _ = _ := by rw [e2, inv_mul_cancel₀ hne]; ring
  have huH : ∀ ζ, u ζ * H ζ = ∫ ζ', k (ζ, ζ') * (u ζ * v ζ') := fun ζ => by
    rw [hH, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ζ' => by ring)
  have huHi : Integrable fun ζ => u ζ * H ζ := by
    simp only [huH]; exact hi.integral_prod_left
  simp only [hS]
  refine ⟨?_, (integrable_cap_chart hh hρ₁ hF hlens huHi).const_mul h, ?_⟩
  · filter_upwards [ae_capPt hh hρ₁ hF hlens hin] with z hz hFz
    exact ((integrable_cap_chart hh hρ₁ hF' hlens (hz hFz (hune z hFz))).const_mul _).congr
      (hpt z hFz).symm
  · rw [integral_const_mul, integral_cap_chart hh hρ₁ hF hlens H]
    change |h * (h ^ 2 * ∫ ζ, u ζ * H ζ)| ≤ _
    simp only [huH]
    rw [← integral_prod _ hi, ← mul_assoc, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ h * h ^ 2 * (C * A * (halfNorm lam u + halfNorm lam v)) := by gcongr; exact hb
      _ = _ := by rw [hu, hv, halfNorm_scaled, halfNorm_scaled]; ring

end Chart

/-- Splitting of a form, without integrability of the first part. -/
theorem sub_abs_le_integral_add {f g : E3 → ℝ} {a : ℝ} (hf : a ≤ ∫ z, f z) (hg : Integrable g) :
    a - |∫ z, g z| ≤ ∫ z, (f z + g z) := by
  by_cases hi : Integrable f
  · rw [integral_add hi hg]; linarith [neg_abs_le (∫ z, g z)]
  · have h1 : ¬ Integrable fun z => f z + g z := fun h0 => hi <|
      (h0.sub hg).congr (Eventually.of_forall fun z => by simp)
    rw [integral_undef hi] at hf
    rw [integral_undef h1]; linarith [abs_nonneg (∫ z, g z)]

/-! ## The assembly -/

/-- The difference kernel of the entry `(i, j)` and the sheet `b`: the curved sheet with
amplitude `A b i j · J` minus the Euclidean sheet with amplitude `δᵢⱼ`. -/
def diffKer (χ : ℝ → ℝ) (x₁ : E3) (h : ℝ) (ψ : E3 × E3 → E3) (J : E3 × E3 → ℝ)
    (A : Bool → Fin 3 → Fin 3 → E3 × E3 → ℝ) (b : Bool) (i j : Fin 3) (z y : E3) : ℝ :=
  sheetKer χ x₁ 1 h z (ψ (z, y)) (A b i j (z, y) * J (z, y)) -
    sheetKer χ x₁ 1 h z (y - z) (if i = j then 1 else 0)

/-- **The hybrid estimate from the kernel form (`V4`).** For a `GoodMetric` `g` at `x₁`, a family
of bounded launch weights `L χ` supported where `metricWeight g χ x₁ 1` is, and amplitudes with
`A4`'s bounds and diagonal value `δᵢⱼ` such that the hybrid form with `L χ` is the kernel form for
every slope cut `χ`, `HybridCoercivity` holds on every thin enough chart cap at `x₁`. -/
theorem hybridCoercivity_of_kernelForm (h4 : A4Statement) {G : Form3D}
    {DG : E3 → E3 → E3 → E3 →L[ℝ] ℝ} {DΦ₂ : Weight} {r₀ R' : ℝ}
    {e : OpenPartialHomeomorph E3 E3} {g : Form3D} {ρ : ℝ} {x₁ : E3}
    {cg Cg Mg Kg ρ₁ CJ ρA CA : ℝ} {L : (ℝ → ℝ) → ℝ → E3 → Dir → (E3 × E3) →L[ℝ] E3}
    {ψ : E3 × E3 → E3} {J : E3 × E3 → ℝ} {A : Bool → Fin 3 → Fin 3 → E3 × E3 → ℝ}
    (hg : GoodMetric g ρ x₁ cg Cg Mg Kg)
    (hLb : ∀ χ S, SlopeCut χ S → ∃ B, ∀ h x w, ‖L χ h x w‖ ≤ B)
    (hLs : ∀ χ h x w, L χ h x w ≠ 0 → metricWeight g χ x₁ 1 h x w ≠ 0)
    (hρ₁ : 0 < ρ₁) (hCJ : 0 ≤ CJ) (hψ : SmallInvExp x₁ ψ) (hJ : AmpBounds x₁ ρ₁ CJ 1 J)
    (hρA : 0 < ρA) (hCA : 0 ≤ CA)
    (hA : ∀ b i j, AmpBounds x₁ ρA CA (if i = j then 1 else 0) (A b i j))
    (hK : ∀ χ S, SlopeCut χ S → ∀ η, 0 < η → η < ρ / 2 → lensCap x₁ 1 ρ η ⊆ ball x₁ ρ₁ →
      HybridKernelForm G DG DΦ₂ r₀ R' e g x₁ ρ η χ (L χ) ψ J A) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, HybridCoercivity G DG DΦ₂ r₀ R' e g x₁ ρ η := by
  have hρ := hg.ρ_pos
  have hx := hg.norm_x₁
  obtain ⟨O, hO⟩ := exists_frame x₁
  rw [hx] at hO
  obtain ⟨S, cs, ε, χ, g₁, g₂, g₃, hS1, hcs, hχc, he, hχb, hχ0, H, hsym⟩ := exists_cutoff_symbol
  have hχ : SlopeCut χ (2 * S) := slopeCut_of_gaussProfile H (by positivity) he hχb hχ0
  obtain ⟨B, hB⟩ := hLb χ (2 * S) hχ
  obtain ⟨a, ha, hA4⟩ := h4
  obtain ⟨C₁, hC₁, hA1⟩ := a1 1 a one_pos ha
  -- the amplitudes `A b i j · J`
  set C' := (1 + 2 * CA * ρA) * CJ + (1 + 2 * CJ * ρ₁) * CA with hC'
  have hC'0 : 0 ≤ C' := by positivity
  have hAJ : ∀ b i j, AmpBounds x₁ (min ρA ρ₁) C' (if i = j then 1 else 0)
      (fun q => A b i j q * J q) := fun b i j => by
    have k := ampBounds_mul (hA b i j) hJ hCA hCJ (α := 1) (α' := 1)
      (by split_ifs <;> simp) (by simp)
    rwa [mul_one] at k
  have hρ' : 0 < min ρA ρ₁ := lt_min hρA hρ₁
  -- the Euclidean bound on one lens, with a constant for all thinner ones
  set η₁ := ρ / 4 with hη₁
  have hη₁0 : 0 < η₁ := by positivity
  have hη₁ρ : η₁ < ρ / 2 := by rw [hη₁]; linarith
  have hc1 : 0 ≤ (1 + 1) * ρ - η₁ := by rw [hη₁]; linarith
  have hq : (1 - 1 ^ 2) * ρ ^ 2 < ((1 + 1) * ρ - η₁) ^ 2 := by
    have : 0 < (1 + 1) * ρ - η₁ := by rw [hη₁]; linarith
    rw [show (1 : ℝ) - 1 ^ 2 = 0 by norm_num, zero_mul]; positivity
  obtain ⟨ρL, hρL, hlens₁⟩ : ∃ ρL : ℝ, 0 < ρL ∧
      ∀ z ∈ lensCap x₁ 1 ρ η₁, ρL ≤ O (z + (1 : ℝ) • x₁) 2 :=
    ⟨_, div_pos (sub_pos.2 hq) (by positivity : (0 : ℝ) < 2 * 1 * ρ),
      fun z hz => lens_third_coord hρ hx one_pos hc1 hO hz⟩
  obtain ⟨κ, hκ, hlow⟩ := ThinCapCoercivity3D.exists_kernel_lower_unif (lam := 1) H he hχc
    (fun l => (hχb l).1) hcs hsym one_pos hρ hρL hx zero_le_one hlens₁
  -- the size of the lens, for the diagonal (`a = 1`) and the off-diagonal (`a = 0`) entries
  set Aε := κ / (24 * C₁) with hAε
  have hAε0 : 0 < Aε := by positivity
  have hCA1 : C₁ * Aε = κ / 24 := by rw [hAε]; field_simp
  obtain ⟨ρ₀₁, hρ₀₁, hA4₁⟩ := hA4 ρ 1 (2 * S) 1 (min ρA ρ₁) C' x₁ O χ ψ hρ hx one_pos le_rfl hO
    hχ hψ hρ' hC'0 Aε hAε0
  obtain ⟨ρ₀₀, hρ₀₀, hA4₀⟩ := hA4 ρ 1 (2 * S) 0 (min ρA ρ₁) C' x₁ O χ ψ hρ hx one_pos le_rfl hO
    hχ hψ hρ' hC'0 Aε hAε0
  obtain ⟨η₂, hη₂, hball⟩ := exists_lensCap_subset_ball one_pos hρ hx
    (lt_min (lt_min hρ₀₁ hρ₀₀) hρ₁)
  refine ⟨min η₁ η₂, lt_min hη₁0 hη₂, fun η ⟨hη, hη'⟩ => ?_⟩
  have hηη₁ : η < η₁ := hη'.trans_le (min_le_left _ _)
  have hηρ : η < ρ / 2 := hηη₁.trans hη₁ρ
  have hb := hball η (hη'.le.trans (min_le_right _ _))
  have hlens : ∀ z ∈ lensCap x₁ 1 ρ η, ρL ≤ O (z + (1 : ℝ) • x₁) 2 := fun z hz =>
    hlens₁ z (lensCap_mono hηη₁.le hz)
  obtain ⟨h₁, hh₁, hA4₁⟩ := hA4₁ η hη
    (hb.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨h₀', hh₀', hA4₀⟩ := hA4₀ η hη
    (hb.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨h₂, hh₂, hKF⟩ := hK χ (2 * S) hχ η hη hηρ (hb.trans (ball_subset_ball (min_le_right _ _)))
  have hc : 0 ≤ (1 + 1) * ρ - η := by linarith
  obtain ⟨K, hK0, hdual⟩ := exists_vec_cap_duality (lam := 1) (O := O) one_pos hρ hρL hx
    zero_le_one hlens
  set gap := ((1 + 1) * ρ - η) ^ 2 - (ρ / 2 + 1 * ρ) ^ 2 with hgap
  have hgap0 : 0 < gap :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero)
  set hm := min (min (min h₁ h₀') h₂) (min 1 (gap / (2 * S) ^ 2)) with hhm
  have hm0 : 0 < hm := lt_min (lt_min (lt_min hh₁ hh₀') hh₂)
    (lt_min one_pos (div_pos hgap0 (by positivity)))
  set D := capDepth x₁ 1 ρ η
  -- the lower bound of the hybrid form
  have main : ∀ h ∈ Ioo 0 hm, ∀ F : E3 → E3, Measurable F → (∃ m, ∀ x, ‖F x‖ ≤ m) →
      (∀ x ∉ lensCap x₁ 1 ρ η, F x = 0) →
      κ / 2 * h ^ 3 * ∑ i, capHalfNorm 1 O x₁ 1 ((1 + 1) * ρ - η) h (fun z => F z i) ≤
        hybridCapForm G DG DΦ₂ r₀ R' e g x₁ ρ η (L χ) h F := by
    intro h ⟨hh, hh'⟩ F hFm hFb hF0
    have hhl := hh'.trans_le (min_le_left _ _)
    have hhr := hh'.trans_le (min_le_right _ _)
    have hh1 : h ≤ 1 := hhr.le.trans (min_le_left _ _)
    have hcl : (ρ / 2 + 1 * ρ) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + 1) * ρ - η) ^ 2 := by
      have h2 := hhr.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    obtain ⟨m, hm⟩ := hFb
    have hb3 : ∀ i z, |F z i| ≤ m := fun i z => by
      rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le (F z) i).trans (hm z)
    have hFi : ∀ i, CapFn x₁ 1 ρ η (fun z => F z i) := fun i =>
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.measurable.comp hFm,
        ⟨m, hb3 i⟩, fun z hz => by beta_reduce; rw [hF0 z hz]; rfl⟩
    have hF0' : ∀ i y, ρ < ‖y‖ → F y i = 0 := fun i y hy => by
      rw [hF0 y fun h0 => absurd h0.1 (not_le.2 hy)]; rfl
    set N : Fin 3 → ℝ := fun i => capHalfNorm 1 O x₁ 1 ((1 + 1) * ρ - η) h (fun z => F z i)
      with hN
    -- the difference kernels
    have hdiff : ∀ b i j, ∃ k : E3 × E3 → ℝ, RateKernel a k Aε ∧
        ∀ z ∈ lensCap x₁ 1 ρ η, ∀ y ∈ lensCap x₁ 1 ρ η, z ≠ y →
          h * rexp ((D z - D y) / h) * diffKer χ x₁ h ψ J A b i j z y =
            k (capPt O x₁ 1 ((1 + 1) * ρ - η) h z, capPt O x₁ 1 ((1 + 1) * ρ - η) h y) := by
      intro b i j
      by_cases hij : i = j
      · have k0 := hAJ b i j
        rw [ite_eq_left hij] at k0
        obtain ⟨k, hk, hkE⟩ := hA4₁ h ⟨hh, hhl.trans_le ((min_le_left _ _).trans
          (min_le_left _ _))⟩ _ k0
        refine ⟨k, hk, fun z hz y hy hzy => ?_⟩
        rw [diffKer, ite_eq_left hij]; exact hkE z hz y hy hzy
      · have k0 := hAJ b i j
        rw [ite_eq_right hij] at k0
        obtain ⟨k, hk, hkE⟩ := hA4₀ h ⟨hh, hhl.trans_le ((min_le_left _ _).trans
          (min_le_right _ _))⟩ _ k0
        refine ⟨k, hk, fun z hz y hy hzy => ?_⟩
        rw [diffKer, ite_eq_right hij]; exact hkE z hz y hy hzy
    choose k hk hkE using hdiff
    have hD := fun b i j => integral_diff_kernel₂ hA1 (hk b i j) hh hρL hx zero_le_one (hFi i)
      (hFi j) hlens (hkE b i j)
    have hDi : ∀ b i j, Integrable fun z => rexp (2 * D z / h) * F z i *
        ∫ y, diffKer χ x₁ h ψ J A b i j z y * F y j := fun b i j => (hD b i j).2.1
    have hDb : ∀ b i j, |∫ z, rexp (2 * D z / h) * F z i *
        ∫ y, diffKer χ x₁ h ψ J A b i j z y * F y j| ≤ κ / 24 * h ^ 3 * (N i + N j) := by
      intro b i j
      have := (hD b i j).2.2
      rw [hCA1] at this
      exact this
    -- each entry is `δᵢⱼ` times the Euclidean form plus two difference forms
    have hT : ∀ i j, ∫ z, rexp (2 * D z / h) * F z i *
        ∫ y, (∑ b : Bool, sheetKer χ x₁ 1 h z (ψ (z, y)) (A b i j (z, y) * J (z, y))) * F y j =
        ∫ z, ((if i = j then 1 else 0) *
            (rexp (2 * D z / h) * F z i * ∫ y, 2 * sheetKer χ x₁ 1 h z (y - z) 1 * F y j) +
          (rexp (2 * D z / h) * F z i * (∫ y, diffKer χ x₁ h ψ J A true i j z y * F y j) +
            rexp (2 * D z / h) * F z i * ∫ y, diffKer χ x₁ h ψ J A false i j z y * F y j)) := by
      intro i j
      refine integral_congr_ae ?_
      filter_upwards [(hD true i j).1, (hD false i j).1] with z hzt hzf
      by_cases hFz : F z i = 0
      · simp [hFz]
      · have i1 : Integrable fun y => 2 * sheetKer χ x₁ 1 h z (y - z) 1 * F y j := by
          simpa only [mul_assoc] using
            ((integrable_sheetKer_flat (x₁ := x₁) (d := 1) (h := h) hχ (hFi j).1 (hb3 j)
              (hF0' j) z).const_mul 2)
        have i1c : Integrable fun y => (if i = j then (1 : ℝ) else 0) *
            (2 * sheetKer χ x₁ 1 h z (y - z) 1 * F y j) := i1.const_mul _
        have i2 : Integrable fun y => diffKer χ x₁ h ψ J A true i j z y * F y j := hzt hFz
        have i3 : Integrable fun y => diffKer χ x₁ h ψ J A false i j z y * F y j := hzf hFz
        have i23 : Integrable fun y => diffKer χ x₁ h ψ J A true i j z y * F y j +
            diffKer χ x₁ h ψ J A false i j z y * F y j := i2.add i3
        have e1 : ∫ y, (∑ b : Bool, sheetKer χ x₁ 1 h z (ψ (z, y))
              (A b i j (z, y) * J (z, y))) * F y j =
            (if i = j then 1 else 0) * (∫ y, 2 * sheetKer χ x₁ 1 h z (y - z) 1 * F y j) +
              ((∫ y, diffKer χ x₁ h ψ J A true i j z y * F y j) +
                ∫ y, diffKer χ x₁ h ψ J A false i j z y * F y j) := by
          rw [← integral_add i2 i3, ← integral_const_mul, ← integral_add i1c i23]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [Fintype.sum_bool, diffKer, sheetKer]
          split_ifs <;> ring
        rw [e1]; ring
    -- the Euclidean form of each component
    have hflat : ∀ i, κ * h ^ 3 * N i ≤ ∫ z, rexp (2 * D z / h) * F z i *
        ∫ y, 2 * sheetKer χ x₁ 1 h z (y - z) 1 * F y i := by
      intro i
      have hF := hFi i
      have hm' := hb3 i
      have k1 := hlow ((1 + 1) * ρ - η) h hh hh1 (fun z => F z i)
        ⟨hF.1, hF.2.1, fun z hz => hF.2.2 z fun h0 => hz (lensCap_mono hηη₁.le h0)⟩
      have k2 := capForm_eq_kernel (R := 2 * ρ) (by positivity) (by linarith) hx zero_le_one
        (by positivity) hc hcl hh hχc (fun l => (hχb l).1) (fun l => (hχb l).2) hχ0 hF.2.2 hF.1
        hm'
      rw [capForm_euclid_of_le (W := fun h => capWeight χ x₁ 1 h) (by positivity) (by linarith)
        hx zero_le_one (by positivity) hc hcl (fun z _ w hw => capWeight_support hh hχ0 hw)
        hF.2.2] at k2
      simp only [capInner_eq hχc (fun l => (hχb l).1) (fun l => (hχb l).2) (hF0' i) hF.1 hm']
        at k2
      have k3 : ∀ z, ∫ v, capK χ h (z + (1 : ℝ) • x₁) v * F (z + v) i =
          ∫ y, 2 * sheetKer χ x₁ 1 h z (y - z) 1 * F y i := fun z => by
        rw [← integral_sub_right_eq_self _ z]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [capK_eq_sheetKer hχ, add_sub_cancel]
      simp only [k3] at k2
      rw [k2]
      calc κ * h ^ 3 * N i = h⁻¹ * (κ * h ^ 4 * N i) := by field_simp
        _ ≤ _ := by gcongr
    -- the entries
    have hdiag : ∀ i, κ * h ^ 3 * N i - κ / 12 * h ^ 3 * (N i + N i) ≤ ∫ z,
        rexp (2 * D z / h) * F z i * ∫ y, (∑ b : Bool,
          sheetKer χ x₁ 1 h z (ψ (z, y)) (A b i i (z, y) * J (z, y))) * F y i := by
      intro i
      rw [hT i i]
      simp only [ite_true, one_mul]
      have i23 : Integrable fun z => rexp (2 * D z / h) * F z i *
          (∫ y, diffKer χ x₁ h ψ J A true i i z y * F y i) + rexp (2 * D z / h) * F z i *
          ∫ y, diffKer χ x₁ h ψ J A false i i z y * F y i := (hDi true i i).add (hDi false i i)
      refine le_trans ?_ (sub_abs_le_integral_add (hflat i) i23)
      rw [integral_add (hDi true i i) (hDi false i i)]
      have := abs_add_le (∫ z, rexp (2 * D z / h) * F z i *
        ∫ y, diffKer χ x₁ h ψ J A true i i z y * F y i) (∫ z, rexp (2 * D z / h) * F z i *
        ∫ y, diffKer χ x₁ h ψ J A false i i z y * F y i)
      linarith [hDb true i i, hDb false i i]
    have hoff : ∀ i j, i ≠ j → -(κ / 12 * h ^ 3 * (N i + N j)) ≤ ∫ z,
        rexp (2 * D z / h) * F z i * ∫ y, (∑ b : Bool,
          sheetKer χ x₁ 1 h z (ψ (z, y)) (A b i j (z, y) * J (z, y))) * F y j := by
      intro i j hij
      rw [hT i j]
      simp only [ite_eq_right hij, zero_mul, zero_add]
      rw [integral_add (hDi true i j) (hDi false i j)]
      have h1 := neg_abs_le (∫ z, rexp (2 * D z / h) * F z i *
        ∫ y, diffKer χ x₁ h ψ J A true i j z y * F y j)
      have h2 := neg_abs_le (∫ z, rexp (2 * D z / h) * F z i *
        ∫ y, diffKer χ x₁ h ψ J A false i j z y * F y j)
      linarith [hDb true i j, hDb false i j]
    rw [hKF h ⟨hh, hhl.trans_le (min_le_right _ _)⟩ F hFm ⟨m, hm⟩ hF0]
    simp only [Fin.sum_univ_three]
    have d0 := hdiag 0
    have d1 := hdiag 1
    have d2 := hdiag 2
    have o01 := hoff 0 1 (by decide)
    have o02 := hoff 0 2 (by decide)
    have o10 := hoff 1 0 (by decide)
    have o12 := hoff 1 2 (by decide)
    have o20 := hoff 2 0 (by decide)
    have o21 := hoff 2 1 (by decide)
    linarith
  have hg0 : ∀ (z : E3) (w : Dir), cg ≤ g z w w := fun z w => by
    have := hg.lower z w
    rwa [mem_sphere_zero_iff_norm.1 w.2, one_pow, mul_one] at this
  have hcg := hg.c₀_pos
  refine ⟨2 * S / √cg, B, hm, κ / 2 / (3 * K), 1, L χ, hm0, by positivity, hB,
    fun h hh z _ w hw => ?_, fun h hh F hFm hFb hF0 φ hφ hφc => ?_⟩
  · have h1 : capWeight χ x₁ 1 h z w ≠ 0 := fun h0 =>
      hLs χ h z w hw (by rw [metricWeight, h0, zero_div])
    have h2 := capWeight_support hh.1 hχ0 h1
    rw [launch_euclid z (mem_sphere_zero_iff_norm.1 w.2)] at h2
    rw [launch, inner_smul_right, mul_pow, inv_pow, Real.sq_sqrt (hcg.le.trans (hg0 z w)),
      div_pow, Real.sq_sqrt hcg.le]
    calc _ ≤ cg⁻¹ * ((2 * S) ^ 2 * h) := by gcongr; exact hg0 z w
      _ = _ := by ring
  · have hh0 := hh.1
    have hh1 : h ≤ 1 := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have k1 := hdual h hh0 hh1 F hFm hFb hF0 φ hφ hφc
    have k2 := main h hh F hFm hFb hF0
    set P := (∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2
    have hP : 0 ≤ P := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)
    have hprimal : κ / 2 * ∑ i, capHalfNorm 1 O x₁ 1 ((1 + 1) * ρ - η) h (fun z => F z i) ≤
        (h ^ 3)⁻¹ * hybridCapForm G DG DΦ₂ r₀ R' e g x₁ ρ η (L χ) h F := by
      calc _ = (h ^ 3)⁻¹ * (κ / 2 * h ^ 3 *
            ∑ i, capHalfNorm 1 O x₁ 1 ((1 + 1) * ρ - η) h (fun z => F z i)) := by field_simp
        _ ≤ _ := by gcongr
    rw [pow_one]
    exact vec_dual_of_primal (by positivity) hK0 hh0 hP k1 hprimal

/-- **`V4`**: the assembly, `VecThinCapHybrid3D.V4Statement`. -/
theorem v4 : V4Statement := by
  intro _ h4 G DΦ₂ r₀ R' c₀ C M r_c ρ cg Cg Mg Kg δ ρA CA p e g L ψ J ρ₁ CJ A hs _ _ hLb hLs hρ₁
    hCJ hψ hJ hρA hCA hA hK
  exact hybridCoercivity_of_kernelForm h4 hs.good hLb hLs hρ₁ hCJ hψ hJ hρA hCA hA hK

end MathlibExt.Analysis.Scattering.VecThinCapCoercivity3D
