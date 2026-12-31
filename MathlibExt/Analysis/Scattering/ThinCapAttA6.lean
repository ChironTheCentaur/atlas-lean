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

section Flat

variable {d ρ η h S : ℝ} {x₁ : E3} {χ : ℝ → ℝ}

/-- The Euclidean kernel against a bounded function supported in `B̄(0, ρ)`, for `‖z‖ ≤ ρ`: at most
`m` times the integral `K` of `1/‖v‖²` over `B̄(0, 2ρ)`. -/
theorem abs_integral_sheetKer_flat_le (hχ : SlopeCut χ S) {G : E3 → ℝ}
    {m : ℝ} (hm : ∀ y, |G y| ≤ m) (hG0 : ∀ y, ρ < ‖y‖ → G y = 0) {z : E3} (hz : ‖z‖ ≤ ρ) :
    |∫ y, sheetKer χ x₁ d h z (y - z) 1 * G y| ≤
      m * ∫ v : E3, (Metric.closedBall (0 : E3) (2 * ρ)).indicator (fun _ => (1 : ℝ)) v / ‖v‖ ^ 2 := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hK := ((integrable_ball_div_sq (2 * ρ)).const_mul m).comp_sub_right z
  have hpt : ∀ y, ‖sheetKer χ x₁ d h z (y - z) 1 * G y‖ ≤ m *
      ((Metric.closedBall (0 : E3) (2 * ρ)).indicator (fun _ => (1 : ℝ)) (y - z) / ‖y - z‖ ^ 2) :=
    fun y => by
      by_cases hy : ρ < ‖y‖
      · rw [hG0 y hy, mul_zero, norm_zero]
        exact mul_nonneg hm0 (div_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
          (sq_nonneg _))
      · have h2 : y - z ∈ Metric.closedBall (0 : E3) (2 * ρ) := by
          rw [mem_closedBall_zero_iff]; linarith [norm_sub_le y z, not_lt.1 hy]
        rw [indicator_of_mem h2, sheetKer, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ (‖y - z‖ ^ 2)⁻¹), one_div, mul_comm m]
        have h3 := abs_gaussCut_le (fun l => (hχ.mem l).1) (fun l => (hχ.mem l).2)
          (slope x₁ d h z (y - z))
        calc _ ≤ 1 * (‖y - z‖ ^ 2)⁻¹ * m := by gcongr; exact hm y
          _ = _ := by ring
  calc |∫ y, sheetKer χ x₁ d h z (y - z) 1 * G y|
      ≤ ∫ y, m * ((Metric.closedBall (0 : E3) (2 * ρ)).indicator (fun _ => (1 : ℝ)) (y - z) /
          ‖y - z‖ ^ 2) := by
        rw [← Real.norm_eq_abs]; exact norm_integral_le_of_norm_le hK (Eventually.of_forall hpt)
    _ = _ := by
        rw [integral_const_mul]
        congr 1
        exact integral_sub_right_eq_self
          (fun v : E3 => (Metric.closedBall (0 : E3) (2 * ρ)).indicator (fun _ => (1 : ℝ)) v /
            ‖v‖ ^ 2) z

/-- **The Euclidean form's integrand is integrable**, for two functions on the cap. -/
theorem integrable_flat (hχ : SlopeCut χ S) (hx : ‖x₁‖ = ρ) (hd : 0 ≤ d) (hh : 0 < h)
    {F G : E3 → ℝ} (hF : CapFn x₁ d ρ η F) (hG : CapFn x₁ d ρ η G) :
    Integrable fun z => rexp (2 * capDepth x₁ d ρ η z / h) * F z *
      ∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * G y := by
  obtain ⟨hFm, ⟨mF, hmF⟩, hF0⟩ := hF
  obtain ⟨hGm, ⟨mG, hmG⟩, hG0⟩ := hG
  have hG0' : ∀ y, ρ < ‖y‖ → G y = 0 := fun y hy => hG0 y fun h0 => absurd h0.1 (not_le.2 hy)
  set K := ∫ v : E3, (Metric.closedBall (0 : E3) (2 * ρ)).indicator (fun _ => (1 : ℝ)) v / ‖v‖ ^ 2
  have hK0 : 0 ≤ K := integral_nonneg fun v =>
    div_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (sq_nonneg _)
  have hmF0 : 0 ≤ mF := (abs_nonneg _).trans (hmF 0)
  have hmG0 : 0 ≤ mG := (abs_nonneg _).trans (hmG 0)
  set B := rexp (((1 + d) * ρ) ^ 2 / h) * mF * (2 * (mG * K))
  have hB0 : 0 ≤ B := by positivity
  have hgi : Integrable ((Metric.closedBall (0 : E3) ρ).indicator fun _ => B) :=
    (integrableOn_const (measure_closedBall_lt_top (x := (0 : E3)) (r := ρ)).ne).integrable_indicator
      measurableSet_closedBall
  have hgc := measurable_gaussCut hχ.smooth.continuous
  have hjm : Measurable fun p : E3 × E3 => 2 * sheetKer χ x₁ d h p.1 (p.2 - p.1) 1 * G p.2 := by
    unfold sheetKer ThinCapDefs3D.slope
    exact (measurable_const.mul (((hgc.comp (by fun_prop)).mul (by fun_prop)).mul
      measurable_const)).mul (hGm.comp measurable_snd)
  have him : StronglyMeasurable fun z => ∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * G y :=
    hjm.stronglyMeasurable.integral_prod_right'
  have hDm : Measurable fun z => rexp (2 * capDepth x₁ d ρ η z / h) := by
    unfold capDepth; fun_prop
  refine hgi.mono' ((hDm.mul hFm).aestronglyMeasurable.mul him.aestronglyMeasurable)
    (Eventually.of_forall fun z => ?_)
  by_cases hz : F z = 0
  · rw [hz, mul_zero, zero_mul, norm_zero]
    exact indicator_nonneg (fun _ _ => hB0) _
  have hzL : z ∈ lensCap x₁ d ρ η := by_contra fun hc => hz (hF0 z hc)
  have hzb : z ∈ Metric.closedBall (0 : E3) ρ := mem_closedBall_zero_iff.2 hzL.1
  rw [indicator_of_mem hzb, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : rexp (2 * capDepth x₁ d ρ η z / h) ≤ rexp (((1 + d) * ρ) ^ 2 / h) := by
    apply Real.exp_le_exp.2
    rw [div_le_div_iff_of_pos_right hh, capDepth]
    have h1 : ‖z + d • x₁‖ ≤ (1 + d) * ρ := by
      calc ‖z + d • x₁‖ ≤ ‖z‖ + ‖d • x₁‖ := norm_add_le _ _
        _ = ‖z‖ + d * ρ := by rw [norm_smul, Real.norm_of_nonneg hd, hx]
        _ ≤ (1 + d) * ρ := by linarith [hzL.1]
    have h2 : ‖z + d • x₁‖ ^ 2 ≤ ((1 + d) * ρ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg ((1 + d) * ρ - η)]
  have hi : |∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * G y| ≤ 2 * (mG * K) := by
    have e : (∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * G y) =
        2 * ∫ y, sheetKer χ x₁ d h z (y - z) 1 * G y := by
      rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun y => by ring)
    rw [e, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left (abs_integral_sheetKer_flat_le hχ hmG hG0' hzL.1)
      zero_le_two
  calc _ ≤ rexp (((1 + d) * ρ) ^ 2 / h) * mF * (2 * (mG * K)) := by
        gcongr
        · exact hmF z
  _ = B := rfl

end Flat

section Components

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

variable {d ρ η h : ℝ} {x₁ : E3} {N : ℕ}

/-- A component of a vector cap function is a cap function. -/
theorem capFn_component {F : E3 → Vec N} (hF : VCapFn x₁ d ρ η F) (i : Fin N) :
    CapFn x₁ d ρ η fun z => F z i := by
  obtain ⟨hFm, ⟨m, hm⟩, hF0⟩ := hF
  refine ⟨(EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hFm, ⟨m, fun z => ?_⟩,
    fun z hz => by simp [hF0 z hz]⟩
  have := PiLp.norm_apply_le (F z) i
  rw [Real.norm_eq_abs] at this
  exact this.trans (hm z)

/-- A component of a smooth compactly supported test function. -/
theorem component_test {φ : E3 → Vec N} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (i : Fin N) :
    ContDiff ℝ ∞ (fun z => φ z i) ∧ HasCompactSupport (fun z => φ z i) ∧
      (∀ z, (φ z i) ^ 2 ≤ ‖φ z‖ ^ 2) ∧ ∀ z, ‖fderiv ℝ (fun z => φ z i) z‖ ^ 2 ≤ ‖fderiv ℝ φ z‖ ^ 2 := by
  set L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin N) i
  have hL : (fun z => φ z i) = fun z => L (φ z) := rfl
  refine ⟨by rw [hL]; exact L.contDiff.comp hφ, ?_, fun z => ?_, fun z => ?_⟩
  · rw [hL]; exact hφc.comp_left (map_zero L)
  · have := PiLp.norm_apply_le (φ z) i
    rw [Real.norm_eq_abs] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  · have hd : HasFDerivAt φ (fderiv ℝ φ z) z :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have e : fderiv ℝ (fun z => φ z i) z = L.comp (fderiv ℝ φ z) := by
      rw [hL]; exact (L.hasFDerivAt.comp z hd).fderiv
    rw [e]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    calc ‖L.comp (fderiv ℝ φ z)‖ ≤ ‖L‖ * ‖fderiv ℝ φ z‖ := L.opNorm_comp_le _
      _ ≤ 1 * ‖fderiv ℝ φ z‖ := by
          gcongr
          exact L.opNorm_le_bound zero_le_one fun x => by
            rw [one_mul]
            have := PiLp.norm_apply_le x i
            simpa [L] using this
      _ = _ := one_mul _

/-- `e^{D/h} F φ` is integrable for a cap function `F` and a continuous `φ`. -/
theorem integrable_exp_mul (hx : ‖x₁‖ = ρ) (hd : 0 ≤ d) (hh : 0 < h) {F : E3 → ℝ}
    (hF : CapFn x₁ d ρ η F) {φ : E3 → ℝ} (hφ : Continuous φ) :
    Integrable fun z => rexp (capDepth x₁ d ρ η z / h) * F z * φ z := by
  obtain ⟨hFm, ⟨mF, hmF⟩, hF0⟩ := hF
  obtain ⟨Cφ, hCφ⟩ := (isCompact_closedBall (0 : E3) ρ).exists_bound_of_continuousOn
    hφ.continuousOn
  have hmF0 : 0 ≤ mF := (abs_nonneg _).trans (hmF 0)
  set B := rexp (((1 + d) * ρ) ^ 2 / h) * mF * |Cφ|
  have hB0 : 0 ≤ B := by positivity
  have hgi : Integrable ((Metric.closedBall (0 : E3) ρ).indicator fun _ => B) :=
    (integrableOn_const (measure_closedBall_lt_top (x := (0 : E3)) (r := ρ)).ne).integrable_indicator
      measurableSet_closedBall
  have hDm : Measurable fun z => rexp (capDepth x₁ d ρ η z / h) := by
    unfold capDepth; fun_prop
  refine hgi.mono' ((hDm.mul hFm).mul hφ.measurable).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  by_cases hz : F z = 0
  · rw [hz, mul_zero, zero_mul, norm_zero]
    exact indicator_nonneg (fun _ _ => hB0) _
  have hzL : z ∈ lensCap x₁ d ρ η := by_contra fun hc => hz (hF0 z hc)
  have hzb : z ∈ Metric.closedBall (0 : E3) ρ := mem_closedBall_zero_iff.2 hzL.1
  rw [indicator_of_mem hzb, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  have he : rexp (capDepth x₁ d ρ η z / h) ≤ rexp (((1 + d) * ρ) ^ 2 / h) := by
    apply Real.exp_le_exp.2
    rw [div_le_div_iff_of_pos_right hh, capDepth]
    have h1 : ‖z + d • x₁‖ ≤ (1 + d) * ρ := by
      calc ‖z + d • x₁‖ ≤ ‖z‖ + ‖d • x₁‖ := norm_add_le _ _
        _ = ‖z‖ + d * ρ := by rw [norm_smul, Real.norm_of_nonneg hd, hx]
        _ ≤ (1 + d) * ρ := by linarith [hzL.1]
    have h2 : ‖z + d • x₁‖ ^ 2 ≤ ((1 + d) * ρ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg ((1 + d) * ρ - η)]
  have hφz : |φ z| ≤ |Cφ| := by
    have := hCφ z hzb; rw [Real.norm_eq_abs] at this; exact this.trans (le_abs_self _)
  have hFz := hmF z
  calc rexp (capDepth x₁ d ρ η z / h) * |F z| * |φ z|
      ≤ rexp (((1 + d) * ρ) ^ 2 / h) * mF * |Cφ| := by
        apply mul_le_mul (mul_le_mul he hFz (abs_nonneg _) (Real.exp_pos _).le) hφz
          (abs_nonneg _) (by positivity)

end Components

end MathlibExt.Analysis.Scattering.ThinCapAttA6
