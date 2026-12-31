/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapCoercivity3D
public import MathlibExt.Analysis.Scattering.ThinCapAttA3Proof3D

/-!
# Coercivity of the matrix-weighted cap form (`BR-13n`, piece `WA6`)

`WA3` writes the weighted cap form as `Σᵢ Σⱼ` of scalar kernel forms with amplitudes `J i j` that
have `A4`'s bounds and diagonal value `δᵢⱼ`. The diagonal terms are the scalar forms of `A6`; the
off-diagonal terms are difference kernels (their comparison amplitude is `0`), which `A4` makes
small in the chart and `A1` bounds for two functions.

## Main results

* `integral_diff_kernel₂`: `ThinCapCoercivity3D.integral_diff_kernel` for two functions.

## References

* G. Uhlmann, A. Vasy, *The inverse problem for the local geodesic ray transform*, Invent. Math.
  205 (2016), 83-120.
* G. P. Paternain, M. Salo, G. Uhlmann, H. Zhou, *The geodesic X-ray transform with matrix weights*,
  Amer. J. Math. 141 (2019), 1707-1750.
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

open MathlibExt.Analysis.Scattering.ThinCapCoercivity3D

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapAttA6

section Chart

variable {h d r η ρ₁ : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3} {F G : E3 → ℝ}

/-- **The form of a kernel on the cap, for two functions.** If `h e^{(D(z)-D(y))/h} E(z, y)` is
`k` in the chart, and `k` decays with constant `A`, then
`|∫ e^{2D/h} F(z) ∫ E(z, y) G(y)| ≤ C A h³ (N_h(F) + N_h(G))`. -/
theorem integral_diff_kernel₂ {lam a C A : ℝ} {k : E3 × E3 → ℝ} {E : E3 → E3 → ℝ}
    (hC : ∀ (k : E3 × E3 → ℝ) (A : ℝ), RateKernel a k A → ∀ u v : E3 → ℝ, Integrable u →
      MemLp u 2 → Integrable v → MemLp v 2 → Integrable (fun p : E3 × E3 => k p * (u p.1 * v p.2)) ∧
        |∫ p : E3 × E3, k p * (u p.1 * v p.2)| ≤ C * A * (halfNorm lam u + halfNorm lam v))
    (hk : RateKernel a k A) (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hF : CapFn x₀ d r η F) (hG : CapFn x₀ d r η G)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2)
    (hE : ∀ z ∈ lensCap x₀ d r η, ∀ y ∈ lensCap x₀ d r η, z ≠ y →
      h * rexp ((capDepth x₀ d r η z - capDepth x₀ d r η y) / h) * E z y =
        k (capPt O x₀ d ((1 + d) * r - η) h z, capPt O x₀ d ((1 + d) * r - η) h y)) :
    (∀ᵐ z, F z ≠ 0 → Integrable fun y => E z y * G y) ∧
      Integrable (fun z => rexp (2 * capDepth x₀ d r η z / h) * F z * ∫ y, E z y * G y) ∧
      |∫ z, rexp (2 * capDepth x₀ d r η z / h) * F z * ∫ y, E z y * G y| ≤
        C * A * h ^ 3 * (capHalfNorm lam O x₀ d ((1 + d) * r - η) h F +
          capHalfNorm lam O x₀ d ((1 + d) * r - η) h G) := by
  set c := (1 + d) * r - η with hc
  set D := capDepth x₀ d r η
  set X := capPt O x₀ d c h
  set u := scaled h c (framed O x₀ d F) with hu
  set v := scaled h c (framed O x₀ d G) with hv
  obtain ⟨hu1, hu2⟩ := scaled_cap_mem hF hh hρ₁ hx hd hlens c
  obtain ⟨hv1, hv2⟩ := scaled_cap_mem hG hh hρ₁ hx hd hlens c
  have hu1' : Integrable u := by simpa using hu1.re
  have hu2' : MemLp u 2 := by simpa using hu2.re
  have hv1' : Integrable v := by simpa using hv1.re
  have hv2' : MemLp v 2 := by simpa using hv2.re
  obtain ⟨hi, hb⟩ := hC k A hk u v hu1' hu2' hv1' hv2'
  have hcapF : ∀ z, F z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra h0; exact hz (hF.2.2 z h0)
  have hcapG : ∀ z, G z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra h0; exact hz (hG.2.2 z h0)
  have hpt : ∀ z, F z ≠ 0 → (fun y => E z y * G y) =ᵐ[volume] fun y =>
      (h⁻¹ * rexp (-(D z / h))) * (rexp (D y / h) * G y * k (X z, X y)) := fun z hz => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton z)] with y hy
    by_cases hGy : G y = 0
    · simp [hGy]
    · have hzy : z ≠ y := fun h0 => hy (by simp [h0])
      rw [← hE z (hcapF z hz) y (hcapG y hGy) hzy]
      have e1 : rexp (-(D z / h)) * rexp (D y / h) * rexp ((D z - D y) / h) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
      have hne := hh.ne'
      calc E z y * G y = (h⁻¹ * h) * 1 * (E z y * G y) := by rw [inv_mul_cancel₀ hne]; ring
        _ = _ := by rw [← e1]; ring
  have hin : ∀ᵐ ζ, u ζ ≠ 0 → Integrable fun ζ' => v ζ' * k (ζ, ζ') := by
    filter_upwards [hi.prod_right_ae] with ζ hζ h0
    refine (hζ.const_mul (u ζ)⁻¹).congr (Eventually.of_forall fun ζ' => ?_)
    simp only
    field_simp
  have hune : ∀ z, F z ≠ 0 → u (X z) ≠ 0 := fun z hz => by
    have h1 : O (z + d • x₀) ∈ upper := hρ₁.trans_le (hlens z (hcapF z hz))
    have h2 : 0 < O (z + d • x₀) 2 := h1
    change scaled h c (framed O x₀ d F) (chart h c (O (z + d • x₀))) ≠ 0
    rw [scaled_chart hh h1, framed, O.symm_apply_apply, add_sub_cancel_right]
    positivity
  set H : E3 → ℝ := fun ζ => ∫ ζ', v ζ' * k (ζ, ζ') with hH
  have hS : ∀ z, rexp (2 * D z / h) * F z * ∫ y, E z y * G y =
      h * (rexp (D z / h) * F z * H (X z)) := fun z => by
    by_cases hz : F z = 0
    · simp [hz]
    · rw [integral_congr_ae (hpt z hz), integral_const_mul,
        integral_cap_chart hh hρ₁ hG hlens fun ζ' => k (X z, ζ')]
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
    exact ((integrable_cap_chart hh hρ₁ hG hlens (hz hFz (hune z hFz))).const_mul _).congr
      (hpt z hFz).symm
  · rw [integral_const_mul, integral_cap_chart hh hρ₁ hF hlens H]
    change |h * (h ^ 2 * ∫ ζ, u ζ * H ζ)| ≤ _
    simp only [huH]
    rw [← integral_prod _ hi, ← mul_assoc, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ h * h ^ 2 * (C * A * (halfNorm lam u + halfNorm lam v)) := by gcongr; exact hb
      _ = _ := by rw [hu, hv, halfNorm_scaled, halfNorm_scaled]; ring

end Chart

end MathlibExt.Analysis.Scattering.ThinCapAttA6
