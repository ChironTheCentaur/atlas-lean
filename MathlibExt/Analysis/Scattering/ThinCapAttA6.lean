/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapCoercivity3D
public import MathlibExt.Analysis.Scattering.ThinCapAttA3Proof3D
public import MathlibExt.Analysis.Scattering.ThinCapDifferenceKernel3D

/-!
# Coercivity of the matrix-weighted cap form (`BR-13n`, piece `WA6`)

`WA3` writes the weighted cap form as `Σᵢ Σⱼ` of scalar kernel forms with amplitudes `J i j` that
have `A4`'s bounds and diagonal value `δᵢⱼ`. The diagonal terms are the scalar forms of `A6`; the
off-diagonal terms are difference kernels (their comparison amplitude is `0`), which `A4` makes
small in the chart and `A1` bounds for two functions.

## Main results

* `wa6`: `WA6Statement`, coercivity of the matrix-weighted cap form, unconditional.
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
      m * ∫ v : E3,
        (Metric.closedBall (0 : E3) (2 * ρ)).indicator (fun _ => (1 : ℝ)) v / ‖v‖ ^ 2 := by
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
    (integrableOn_const
      (measure_closedBall_lt_top (x := (0 : E3)) (r := ρ)).ne).integrable_indicator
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
      (∀ z, (φ z i) ^ 2 ≤ ‖φ z‖ ^ 2) ∧
        ∀ z, ‖fderiv ℝ (fun z => φ z i) z‖ ^ 2 ≤ ‖fderiv ℝ φ z‖ ^ 2 := by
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
    (integrableOn_const
      (measure_closedBall_lt_top (x := (0 : E3)) (r := ρ)).ne).integrable_indicator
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

section Main

open MathlibExt.Analysis.Scattering.ThinCapAttDefs3D

/-- `Σᵢ Σⱼ (aᵢ + aⱼ) = 2 N Σᵢ aᵢ`. -/
theorem sum_sum_add {N : ℕ} (a : Fin N → ℝ) : ∑ i, ∑ j, (a i + a j) = 2 * N * ∑ i, a i := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- The inner product of `ℝᴺ` in coordinates. -/
theorem inner_eq_sum {N : ℕ} (x y : Vec N) : inner ℝ x y = ∑ i, x i * y i := by
  simp [PiLp.inner_apply, mul_comm]

/-- **`WA6`**: coercivity of the matrix-weighted cap form on every thin enough lens at `x₁`. -/
theorem wa6 : WA6Statement := by
  intro N g ρ x₁ c₀ CM M K d W ρW hg hρW hW hd hd1
  have hρ := hg.ρ_pos
  have hx := hg.norm_x₁
  obtain ⟨O, hO⟩ := exists_frame x₁
  rw [hx] at hO
  obtain ⟨S, cs, ε, χ, g₁, g₂, g₃, hS1, hcs, hχc, he, hχb, hχ0, H, hsym⟩ := exists_cutoff_symbol
  have hχ : SlopeCut χ (2 * S) := slopeCut_of_gaussProfile H (by positivity) he hχb hχ0
  obtain ⟨a, ha, hA4⟩ := ThinCapDifferenceKernel3D.a4
  obtain ⟨C₁, hC₁, hA1⟩ := a1 1 a one_pos ha
  obtain ⟨ψ, J, ρJ, CJ, hρJ, -, hCJ, hψ, hJ, hA3⟩ :=
    ThinCapAttA3Proof3D.wa3_proved N g ρ x₁ c₀ CM M K W ρW hg hρW hW
  set η₁ := d * ρ / 4 with hη₁
  have hdρ : 0 < d * ρ := by positivity
  have hη₁0 : 0 < η₁ := by positivity
  have hη₁ρ : η₁ < ρ / 2 := by rw [hη₁]; nlinarith
  have hq : (1 - d ^ 2) * ρ ^ 2 < ((1 + d) * ρ - η₁) ^ 2 := by
    have : ρ < (1 + d) * ρ - η₁ := by rw [hη₁]; linarith
    nlinarith [pow_lt_pow_left₀ this hρ.le two_ne_zero, mul_pos hdρ hdρ]
  have hc1 : 0 ≤ (1 + d) * ρ - η₁ := by nlinarith
  obtain ⟨ρ₁, hρ₁, hlens₁⟩ : ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ z ∈ lensCap x₁ d ρ η₁, ρ₁ ≤ O (z + d • x₁) 2 :=
    ⟨_, div_pos (sub_pos.2 hq) (by positivity : 0 < 2 * d * ρ),
      fun z hz => lens_third_coord hρ hx hd hc1 hO hz⟩
  obtain ⟨κ, hκ, hlow⟩ := exists_kernel_lower_unif (lam := 1) H he hχc (fun l => (hχb l).1) hcs hsym
    one_pos hρ hρ₁ hx hd.le hlens₁
  set A := κ / (8 * ((N : ℝ) + 1) * C₁) with hA
  have hA0 : 0 < A := by positivity
  obtain ⟨ρ₀, hρ₀, hA4₁⟩ := hA4 ρ d (2 * S) 1 ρJ CJ x₁ O χ ψ hρ hx hd hd1 hO hχ hψ hρJ hCJ A hA0
  obtain ⟨ρ₀', hρ₀', hA4₀⟩ := hA4 ρ d (2 * S) 0 ρJ CJ x₁ O χ ψ hρ hx hd hd1 hO hχ hψ hρJ hCJ A hA0
  obtain ⟨η₂, hη₂, hball⟩ := exists_lensCap_subset_ball hd hρ hx (lt_min (lt_min hρ₀ hρ₀') hρJ)
  refine ⟨min η₁ η₂, lt_min hη₁0 hη₂, fun η ⟨hη, hη'⟩ => ?_⟩
  have hηη₁ : η < η₁ := hη'.trans_le (min_le_left _ _)
  have hηρ : η < ρ / 2 := hηη₁.trans hη₁ρ
  have hb := hball η (hη'.le.trans (min_le_right _ _))
  have hlens : ∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2 := fun z hz =>
    hlens₁ z (lensCap_mono hηη₁.le hz)
  obtain ⟨h₁, hh₁, hA4₁⟩ := hA4₁ η hη
    (hb.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))))
  obtain ⟨h₁', hh₁', hA4₀⟩ := hA4₀ η hη
    (hb.trans (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))))
  obtain ⟨h₂, hh₂, hA3⟩ := hA3 χ (2 * S) d η hχ hd hd1 hη hηρ
    (hb.trans (ball_subset_ball (min_le_right _ _)))
  have hc : 0 ≤ (1 + d) * ρ - η := by linarith
  have hqη : (1 - d ^ 2) * ρ ^ 2 < ((1 + d) * ρ - η) ^ 2 :=
    hq.trans_le (pow_le_pow_left₀ hc1 (by linarith) 2)
  obtain ⟨cd, hcd, hdual⟩ := exists_hdual (lam := 1) one_pos hρ hx hd hc hqη hO
  set gap := ((1 + d) * ρ - η) ^ 2 - (ρ / 2 + d * ρ) ^ 2 with hgap
  have hgap0 : 0 < gap :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero)
  set hm := min (min (min h₁ h₁') h₂) (min 1 (gap / (2 * S) ^ 2)) with hhm
  set Nh : ℝ → (E3 → ℝ) → ℝ := fun h G => capHalfNorm 1 O x₁ d ((1 + d) * ρ - η) h G
  -- the lower bound of the curved form
  have main : ∀ h ∈ Ioo 0 hm, ∀ F : E3 → Vec N, VCapFn x₁ d ρ η F →
      κ / 2 * h ^ 3 * ∑ i, Nh h (fun z => F z i) ≤
        wCapForm g (metricDeriv g) (ρ / 2) (2 * ρ) W x₁ d ρ η (metricWeight g χ x₁ d) h F := by
    intro h ⟨hh, hh'⟩ F hF
    have hhl := hh'.trans_le (min_le_left _ _)
    have hhr := hh'.trans_le (min_le_right _ _)
    have hh1 : h ≤ 1 := hhr.le.trans (min_le_left _ _)
    have hhA₁ : h < h₁ := hhl.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hhA₀ : h < h₁' := hhl.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hh3 : h < h₂ := hhl.trans_le (min_le_right _ _)
    have hcl : (ρ / 2 + d * ρ) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + d) * ρ - η) ^ 2 := by
      have h2 := hhr.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    rw [hA3 h ⟨hh, hh3⟩ F hF]
    set D := capDepth x₁ d ρ η with hD
    have hFi := capFn_component hF
    have hN0 : ∀ G, 0 ≤ Nh h G := fun G => capHalfNorm_nonneg _ _ _ _ _ _ _
    -- the flat part of one component
    have hflat : ∀ G, CapFn x₁ d ρ η G → κ * h ^ 3 * Nh h G ≤
        ∫ z, rexp (2 * D z / h) * G z * ∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * G y := by
      intro G hG
      obtain ⟨m, hm⟩ := hG.2.1
      have hG0 : ∀ y, ρ < ‖y‖ → G y = 0 := fun y hy =>
        hG.2.2 y fun h0 => absurd h0.1 (not_le.2 hy)
      have k1 := hlow ((1 + d) * ρ - η) h hh hh1 G
        ⟨hG.1, hG.2.1, fun z hz => hG.2.2 z fun h0 => hz (lensCap_mono hηη₁.le h0)⟩
      have k2 := capForm_eq_kernel (R := 2 * ρ) (by positivity) (by linarith) hx hd.le
        (by positivity) hc hcl hh hχc (fun l => (hχb l).1) (fun l => (hχb l).2) hχ0 hG.2.2 hG.1 hm
      rw [capForm_euclid_of_le (W := fun h => capWeight χ x₁ d h) (by positivity) (by linarith) hx
        hd.le (by positivity) hc hcl (fun z _ w hw => capWeight_support hh hχ0 hw) hG.2.2] at k2
      simp only [capInner_eq hχc (fun l => (hχb l).1) (fun l => (hχb l).2) hG0 hG.1 hm] at k2
      have k3 : ∀ z, ∫ v, capK χ h (z + d • x₁) v * G (z + v) =
          ∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * G y := fun z => by
        rw [← integral_sub_right_eq_self _ z]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [capK_eq_sheetKer hχ, add_sub_cancel]
      simp only [k3] at k2
      rw [k2]
      calc κ * h ^ 3 * Nh h G = h⁻¹ * (κ * h ^ 4 * Nh h G) := by field_simp
        _ ≤ _ := by gcongr
    -- the difference kernels
    have hk : ∀ i j : Fin N, ∃ k : E3 × E3 → ℝ, RateKernel a k A ∧
        ∀ z ∈ lensCap x₁ d ρ η, ∀ y ∈ lensCap x₁ d ρ η, z ≠ y →
          h * rexp ((D z - D y) / h) * (sheetKer χ x₁ d h z (ψ (z, y)) (J i j (z, y)) -
            sheetKer χ x₁ d h z (y - z) (if i = j then 1 else 0)) =
          k (chart h ((1 + d) * ρ - η) (O (z + d • x₁)),
            chart h ((1 + d) * ρ - η) (O (y + d • x₁))) := by
      intro i j
      by_cases hij : i = j
      · have e : (if i = j then (1 : ℝ) else 0) = 1 := ite_eq_left_iff.2 fun h0 => absurd hij h0
        have hJ' := hJ i j
        rw [e] at hJ' ⊢
        exact hA4₁ h ⟨hh, hhA₁⟩ (J i j) hJ'
      · have e : (if i = j then (1 : ℝ) else 0) = 0 := ite_eq_right_iff.2 fun h0 => absurd h0 hij
        have hJ' := hJ i j
        rw [e] at hJ' ⊢
        exact hA4₀ h ⟨hh, hhA₀⟩ (J i j) hJ'
    choose k hkR hkE using hk
    set E : Fin N → Fin N → E3 → E3 → ℝ := fun i j z y =>
      sheetKer χ x₁ d h z (ψ (z, y)) (J i j (z, y)) -
        sheetKer χ x₁ d h z (y - z) (if i = j then 1 else 0) with hE
    have hdk := fun i j => integral_diff_kernel₂ (lam := 1) (E := E i j) hA1 (hkR i j) hh hρ₁ hx
      hd.le (hFi i) (hFi j) hlens (hkE i j)
    set fl : Fin N → Fin N → E3 → ℝ := fun i j z =>
      rexp (2 * D z / h) * F z i * ∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * F y j with hfl
    set df : Fin N → Fin N → E3 → ℝ := fun i j z =>
      rexp (2 * D z / h) * F z i * ∫ y, E i j z y * F y j with hdf
    set T : Fin N → Fin N → E3 → ℝ := fun i j z =>
      rexp (2 * D z / h) * F z i * ∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y)) (J i j (z, y)) * F y j
      with hT
    have hsplit : ∀ i j, T i j =ᵐ[volume] fun z =>
        (if i = j then (1 : ℝ) else 0) * fl i j z + 2 * df i j z := fun i j => by
      filter_upwards [(hdk i j).1] with z hz
      by_cases hFz : F z i = 0
      · simp [hT, hfl, hdf, hFz]
      · obtain ⟨m, hm⟩ := (hFi j).2.1
        have hF0 : ∀ y, ρ < ‖y‖ → F y j = 0 := fun y hy =>
          (hFi j).2.2 y fun h0 => absurd h0.1 (not_le.2 hy)
        have i1 := integrable_sheetKer_flat (x₁ := x₁) (d := d) (h := h) hχ (hFi j).1 hm hF0 z
        have i3 : ∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y)) (J i j (z, y)) * F y j =
            (if i = j then (1 : ℝ) else 0) * (2 * ∫ y, sheetKer χ x₁ d h z (y - z) 1 * F y j) +
              2 * ∫ y, E i j z y * F y j := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
            ← integral_add ((i1.const_mul 2).const_mul _) ((hz hFz).const_mul 2)]
          refine integral_congr_ae (Eventually.of_forall fun y => ?_)
          simp only [hE, sheetKer]; ring
        have i4 : ∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * F y j =
            2 * ∫ y, sheetKer χ x₁ d h z (y - z) 1 * F y j := by
          rw [← integral_const_mul]; simp only [mul_assoc]
        simp only [hT, hfl, hdf]
        rw [i3, i4]; ring
    have hTint : ∀ i j, Integrable (T i j) := fun i j =>
      (((integrable_flat hχ hx hd.le hh (hFi i) (hFi j)).const_mul _).add
        ((hdk i j).2.1.const_mul 2)).congr (hsplit i j).symm
    have hTval : ∀ i j, ∫ z, T i j z = (if i = j then (1 : ℝ) else 0) * (∫ z, fl i j z) +
        2 * ∫ z, df i j z := fun i j => by
      rw [integral_congr_ae (hsplit i j), integral_add
        ((integrable_flat hχ hx hd.le hh (hFi i) (hFi j)).const_mul _)
        ((hdk i j).2.1.const_mul 2), integral_const_mul, integral_const_mul]
    have e1 : ∀ z, rexp (2 * D z / h) * ∑ i, ∑ j, F z i *
        ∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y)) (J i j (z, y)) * F y j = ∑ i, ∑ j, T i j z :=
      fun z => by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [hT]; ring
    simp only [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hTint i j]
    have hsum : ∑ i, ∫ z, ∑ j, T i j z =
        (∑ i, ∫ z, fl i i z) + 2 * ∑ i, ∑ j, ∫ z, df i j z := by
      rw [Finset.mul_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans Finset.sum_add_distrib
      rw [integral_finsetSum _ fun j _ => hTint i j, Finset.mul_sum]
      simp only [hTval, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true]
    rw [hsum]
    set X := ∑ i, Nh h (fun z => F z i)
    have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => hN0 _
    have hlo : κ * h ^ 3 * X ≤ ∑ i, ∫ z, fl i i z := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => hflat _ (hFi i)
    have hdiff : |∑ i, ∑ j, ∫ z, df i j z| ≤ C₁ * A * h ^ 3 * (2 * N * X) := by
      calc |∑ i, ∑ j, ∫ z, df i j z| ≤ ∑ i, ∑ j, |∫ z, df i j z| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ i, ∑ j, C₁ * A * h ^ 3 * (Nh h (fun z => F z i) + Nh h (fun z => F z j)) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (hdk i j).2.2
        _ = C₁ * A * h ^ 3 * ∑ i, ∑ j, (Nh h (fun z => F z i) + Nh h (fun z => F z j)) := by
            simp only [← Finset.mul_sum]
        _ = _ := by rw [sum_sum_add]
    have hCA : 4 * N * (C₁ * A) ≤ κ / 2 := by
      have e : C₁ * A = κ / (8 * ((N : ℝ) + 1)) := by rw [hA]; field_simp
      rw [e, mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have e5 : κ * (8 * ((N : ℝ) + 1)) - 4 * N * κ * 2 = 8 * κ := by ring
      linarith only [e5, hκ]
    have hh3 : 0 ≤ h ^ 3 * X := by positivity
    have e3 : C₁ * A * h ^ 3 * (2 * N * X) * 2 = 4 * N * (C₁ * A) * (h ^ 3 * X) := by ring
    have e4 : κ * h ^ 3 * X - κ / 2 * (h ^ 3 * X) = κ / 2 * h ^ 3 * X := by ring
    have h5 := mul_le_mul_of_nonneg_right hCA hh3
    have h6 := (abs_le.1 hdiff).1
    linarith only [hlo, h5, h6, e3, e4]
  have hg0 : ∀ (z : E3) (w : Dir), c₀ ≤ g z w w := fun z w => by
    have := hg.lower z w
    rwa [mem_sphere_zero_iff_norm.1 w.2, one_pow, mul_one] at this
  have hc₀ := hg.c₀_pos
  refine ⟨2 * S / √c₀, 1 / √c₀, hm, cd * (κ / 2) / ((N : ℝ) + 1), 3,
    metricWeight g χ x₁ d, by positivity, by positivity, fun h z w => ?_, fun h hh z _ w hw => ?_,
    fun h hh F hF φ hφ hφc => ?_⟩
  · rw [metricWeight, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div₀ zero_le_one
      (abs_gaussCut_le (fun l => (hχb l).1) (fun l => (hχb l).2) _) (Real.sqrt_pos.2 hc₀)
      (Real.sqrt_le_sqrt (hg0 z w))
  · have h1 : capWeight χ x₁ d h z w ≠ 0 := fun h0 => hw (by rw [metricWeight, h0, zero_div])
    have h2 := capWeight_support hh.1 hχ0 h1
    rw [launch_euclid z (mem_sphere_zero_iff_norm.1 w.2)] at h2
    rw [launch, inner_smul_right, mul_pow, inv_pow, Real.sq_sqrt (hc₀.le.trans (hg0 z w)), div_pow,
      Real.sq_sqrt hc₀.le]
    calc _ ≤ c₀⁻¹ * ((2 * S) ^ 2 * h) := by gcongr; exact hg0 z w
      _ = _ := by ring
  · have hh1 : h ≤ 1 := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hh0 := hh.1
    have hFi := capFn_component hF
    have k2 := main h hh F hF
    set P := (∫ z, ‖φ z‖ ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2
    have hi1 : Integrable fun z => ‖φ z‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport (f := fun z => ‖φ z‖ ^ 2)
        (hφ.continuous.norm.pow 2) (hφc.comp_left (g := fun x : Vec N => ‖x‖ ^ 2) (by
          rw [norm_zero]; norm_num))
    have hi2 : Integrable fun z => ‖fderiv ℝ φ z‖ ^ 2 :=
      Continuous.integrable_of_hasCompactSupport (f := fun z => ‖fderiv ℝ φ z‖ ^ 2)
        ((hφ.continuous_fderiv (by norm_num)).norm.pow 2)
        ((hφc.fderiv (𝕜 := ℝ)).comp_left (g := fun L : E3 →L[ℝ] Vec N => ‖L‖ ^ 2) (by
          rw [norm_zero]; norm_num))
    have hP0 : 0 ≤ P := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)
    set Ii : Fin N → ℝ := fun i => ∫ z, rexp (capDepth x₁ d ρ η z / h) * F z i * φ z i
    have hk1 : ∀ i, cd * Ii i ^ 2 ≤ P * Nh h (fun z => F z i) := fun i => by
      obtain ⟨hφi, hφci, hφ2, hdφ2⟩ := component_test hφ hφc i
      have k1 := hdual h hh0 hh1 (fun z => F z i) (hFi i) (fun z => φ z i) hφi hφci
      rw [pow_zero, mul_one] at k1
      refine k1.trans (mul_le_mul_of_nonneg_right (add_le_add ?_ ?_)
        (capHalfNorm_nonneg _ _ _ _ _ _ _))
      · exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi1
          (Eventually.of_forall hφ2)
      · exact integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _) hi2
          (Eventually.of_forall hdφ2)
    have hIsum : (∫ z, rexp (capDepth x₁ d ρ η z / h) * inner ℝ (F z) (φ z)) = ∑ i, Ii i := by
      rw [← integral_finsetSum _ fun i _ =>
        integrable_exp_mul hx hd.le hh0 (hFi i) ((component_test hφ hφc i).1.continuous)]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [inner_eq_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hIsum]
    set X := ∑ i, Nh h (fun z => F z i)
    have hX : 0 ≤ X := Finset.sum_nonneg fun i _ => capHalfNorm_nonneg _ _ _ _ _ _ _
    have hI2 : cd * (∑ i, Ii i) ^ 2 ≤ ((N : ℝ) + 1) * (P * X) := by
      have cs : (∑ i, Ii i) ^ 2 ≤ N * ∑ i, Ii i ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := Ii)
      calc cd * (∑ i, Ii i) ^ 2 ≤ cd * (N * ∑ i, Ii i ^ 2) := by gcongr
        _ = N * ∑ i, cd * Ii i ^ 2 := by
            simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ N * ∑ i, P * Nh h (fun z => F z i) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hk1 i) (by positivity)
        _ = N * (P * X) := by rw [← Finset.mul_sum]
        _ ≤ _ := by gcongr; linarith
    calc cd * (κ / 2) / ((N : ℝ) + 1) * h ^ 3 * (∑ i, Ii i) ^ 2 =
          κ / 2 * h ^ 3 * (cd * (∑ i, Ii i) ^ 2) / ((N : ℝ) + 1) := by ring
      _ ≤ κ / 2 * h ^ 3 * (((N : ℝ) + 1) * (P * X)) / ((N : ℝ) + 1) := by gcongr
      _ = P * (κ / 2 * h ^ 3 * X) := by field_simp
      _ ≤ _ := by gcongr

end Main

end MathlibExt.Analysis.Scattering.ThinCapAttA6
