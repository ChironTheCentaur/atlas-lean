/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.ThinCapDefs3D

/-!
# Coercivity on thin caps from the kernel pieces (`BR-13a-6`)

`A3Statement` and `A4Statement` of `ThinCapDefs3D` give `A6Statement`: for a metric that is
Euclidean to first order at `x₁`, the cap form is coercive on every thin enough lens at `x₁`.

The curved form differs from the Euclidean one by the form of the difference kernel. In the chart
of the cap that kernel decays with a small constant (`A4`), so the difference is at most a small
multiple of `h³ N_h` (`A1`), and the Euclidean form is at least `κ h³ N_h`
(`FlatCapFormBound3D.exists_kernel_lower`), with `κ` the same for all thin lenses at `x₁`. The
duality of `GlobalCapDuality3D` turns the bound by `N_h` into the coercivity.

## Main results

* `exists_kernel_lower_unif`: the Euclidean bound with `κ` independent of the level `c`;
* `integral_cap_chart`, `integrable_cap_chart`: integrals over the cap in the chart;
* `integral_diff_kernel`: the form of a kernel on the cap, as a form in the chart;
* `lensCapCoercivity_of_pieces`: `A3Statement → A4Statement → A6Statement`.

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

noncomputable section

namespace MathlibExt.Analysis.Scattering.ThinCapCoercivity3D

/-! ## The level of the chart -/

section Shift

variable {h : ℝ}

theorem unchart_shift (hh : 0 < h) (c c' : ℝ) (ζ : E3) : unchart h c' ζ =
    unchart h c (ζ + ((c' ^ 2 - c ^ 2) / (2 * h)) • EuclideanSpace.single 2 1) := by
  ext i
  fin_cases i
  · simp [unchart]
  · simp [unchart]
  · simp only [unchart, tanSq, PiLp.add_apply, PiLp.smul_apply]
    simp
    congr 1
    field_simp
    ring

theorem scaled_shift (hh : 0 < h) (c c' : ℝ) (f : E3 → ℝ) (ζ : E3) : scaled h c' f ζ =
    rexp (-((c' ^ 2 - c ^ 2) / (2 * h))) *
      scaled h c f (ζ + ((c' ^ 2 - c ^ 2) / (2 * h)) • EuclideanSpace.single 2 1) := by
  rw [scaled, scaled, unchart_shift hh c c', ← mul_div_assoc, ← mul_assoc, ← Real.exp_add]
  congr 3
  simp

theorem capHalfNorm_shift (hh : 0 < h) (c c' lam d : ℝ) (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3)
    (F : E3 → ℝ) : capHalfNorm lam O x₀ d c' h F =
      rexp (-((c' ^ 2 - c ^ 2) / (2 * h))) ^ 2 * capHalfNorm lam O x₀ d c h F := by
  rw [capHalfNorm, capHalfNorm, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  set s := (c' ^ 2 - c ^ 2) / (2 * h)
  set f := framed O x₀ d F
  set e : E3 := s • EuclideanSpace.single 2 1
  have h1 : (fun ζ => (scaled h c' f ζ : ℂ)) =
      ((rexp (-s) : ℝ) : ℂ) • ((fun ζ => (scaled h c f ζ : ℂ)) ∘ fun ζ => ζ + e) := by
    ext ζ
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    rw [scaled_shift hh c c', Complex.ofReal_mul]
  have h2 : ‖𝓕 (fun ζ => (scaled h c' f ζ : ℂ)) ξ‖ =
      rexp (-s) * ‖𝓕 (fun ζ => (scaled h c f ζ : ℂ)) ξ‖ := by
    rw [h1, Real.fourier_eq, Real.fourier_eq]
    have h3 := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar
      (volume : Measure E3) (innerₗ E3) (fun ζ => (scaled h c f ζ : ℂ)) e) ξ
    simp only [VectorFourier.fourierIntegral, innerₗ_apply_apply] at h3
    simp only [Pi.smul_apply, smul_comm _ ((rexp (-s) : ℝ) : ℂ)]
    rw [integral_smul, h3, norm_smul, Circle.norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  simp only
  rw [h2, mul_pow, mul_div_assoc]

theorem capU_shift (hh : 0 < h) (c c' d : ℝ) (x₀ : E3) (F : E3 → ℝ) (p : E3) :
    capU x₀ d c' h F p = rexp (-((c' ^ 2 - c ^ 2) / (2 * h))) * capU x₀ d c h F p := by
  rw [capU, capU, ← mul_assoc, ← Real.exp_add]
  congr 2
  field_simp
  ring

variable {ε c₀ d r η ρ₁ lam : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3}

/-- The Euclidean bound, with a constant that does not depend on the level `c` of the chart. -/
theorem exists_kernel_lower_unif
    (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃)
    (he : ∀ l, ψ (-l) = ψ l) (hψ : Continuous ψ) (hψ0 : ∀ l, 0 ≤ ψ l) (hc₀ : 0 < c₀)
    (hsym : ∀ τ (ξ : E3), c₀ / (1 + τ ^ 2 + ‖ξ‖ ^ 2) ≤ (convSym (capKer ψ τ) ξ).re)
    (hl : 0 < lam) (hr : 0 < r) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ c h : ℝ, 0 < h → h ≤ 1 → ∀ F, CapFn x₀ d r η F →
      κ * h ^ 4 * capHalfNorm lam O x₀ d c h F ≤
        ∫ p, ∫ v, capU x₀ d c h F p * capU x₀ d c h F (p + v) *
          wK ψ (‖v‖ / √h) (depthDiff h p v) := by
  obtain ⟨κ, hκ, hlow⟩ := exists_kernel_lower H he hψ hψ0 hc₀ hsym hl hr hρ₁ hx hd hlens 0
  refine ⟨κ, hκ, fun c h hh h1 F hF => ?_⟩
  have key := hlow h hh h1 F hF
  rw [capHalfNorm_shift hh 0 c]
  simp only [capU_shift hh 0 c]
  set s := rexp (-((c ^ 2 - 0 ^ 2) / (2 * h)))
  have e : ∀ p v : E3, s * capU x₀ d 0 h F p * (s * capU x₀ d 0 h F (p + v)) *
      wK ψ (‖v‖ / √h) (depthDiff h p v) = s ^ 2 * (capU x₀ d 0 h F p * capU x₀ d 0 h F (p + v) *
        wK ψ (‖v‖ / √h) (depthDiff h p v)) := fun p v => by ring
  simp only [e, integral_const_mul]
  calc _ = s ^ 2 * (κ * h ^ 4 * capHalfNorm lam O x₀ d 0 h F) := by ring
    _ ≤ _ := by gcongr

end Shift

/-! ## Integrals over the cap in the chart -/

section Chart

variable {h d r η ρ₁ : ℝ} {x₀ : E3} {O : E3 ≃ₗᵢ[ℝ] E3} {F : E3 → ℝ}

/-- The point `z` of the cap in the chart of level `c`. -/
def capPt (O : E3 ≃ₗᵢ[ℝ] E3) (x₀ : E3) (d c h : ℝ) (z : E3) : E3 := chart h c (O (z + d • x₀))

theorem capPt_two (z : E3) :
    capPt O x₀ d ((1 + d) * r - η) h z 2 = capDepth x₀ d r η z / h := by
  rw [capPt, chart_two, O.norm_map, capDepth]; ring

theorem framed_ne_zero (hρ₁ : 0 < ρ₁) (hF : CapFn x₀ d r η F)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) {p : E3}
    (hp : framed O x₀ d F p ≠ 0) : p ∈ upper := by
  have h1 : O.symm p - d • x₀ ∈ lensCap x₀ d r η := by
    by_contra hc; exact hp (hF.2.2 _ hc)
  have h2 := hlens _ h1
  rw [sub_add_cancel, O.apply_symm_apply] at h2
  exact hρ₁.trans_le h2

/-- Integrals against `e^{D/h} F` are integrals against `scaled` in the chart. -/
theorem integral_cap_chart (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hF : CapFn x₀ d r η F)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) (G : E3 → ℝ) :
    ∫ y, rexp (capDepth x₀ d r η y / h) * F y * G (capPt O x₀ d ((1 + d) * r - η) h y) =
      h ^ 2 * ∫ ζ, scaled h ((1 + d) * r - η) (framed O x₀ d F) ζ * G ζ := by
  set c := (1 + d) * r - η with hc
  rw [integral_scaled hh (fun p hp => framed_ne_zero hρ₁ hF hlens hp) G, ← mul_assoc,
    mul_inv_cancel₀ (by positivity), one_mul,
    ← O.measurePreserving.integral_comp O.toHomeomorph.measurableEmbedding
      (fun p => rexp (chart h c p 2) * framed O x₀ d F p * G (chart h c p)),
    ← integral_add_right_eq_self (fun y => rexp (chart h c (O y) 2) * framed O x₀ d F (O y) *
      G (chart h c (O y))) (d • x₀)]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h1 : chart h c (O (y + d • x₀)) 2 = capDepth x₀ d r η y / h := capPt_two (O := O) y
  simp only [h1, framed, O.symm_apply_apply, add_sub_cancel_right, capPt]

theorem integrable_cap_chart (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hF : CapFn x₀ d r η F)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) {G : E3 → ℝ}
    (hG : Integrable fun ζ => scaled h ((1 + d) * r - η) (framed O x₀ d F) ζ * G ζ) :
    Integrable fun y => rexp (capDepth x₀ d r η y / h) * F y *
      G (capPt O x₀ d ((1 + d) * r - η) h y) := by
  set c := (1 + d) * r - η with hc
  have hinj : InjOn (chart h c) upper := fun p hp q hq hpq => by
    rw [← unchart_chart (c := c) hh hp, hpq, unchart_chart hh hq]
  have h1 := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_upper
    (fun p _ => (hasFDerivAt_chart (c := c) hh p).hasFDerivWithinAt) hinj _).1 hG.integrableOn
  have h2 : Integrable fun p => rexp (chart h c p 2) * framed O x₀ d F p * G (chart h c p) := by
    rw [← integrableOn_iff_integrable_of_support_subset (s := upper) fun p hp =>
      framed_ne_zero hρ₁ hF hlens fun h0 => hp (by simp [h0])]
    refine IntegrableOn.congr_fun (h1.const_mul (h ^ 2)) (fun p hp => ?_) measurableSet_upper
    have hp' : 0 < p 2 := hp
    simp only [det_chartD hh, scaled_chart hh hp, smul_eq_mul]
    rw [abs_of_pos (by positivity)]
    field_simp
  have h3 := ((O.measurePreserving.integrable_comp_emb
    O.toHomeomorph.measurableEmbedding).2 h2).comp_add_right (d • x₀)
  refine h3.congr (Eventually.of_forall fun y => ?_)
  have h4 : chart h c (O (y + d • x₀)) 2 = capDepth x₀ d r η y / h := capPt_two (O := O) y
  simp only [Function.comp_apply, h4, framed, O.symm_apply_apply, add_sub_cancel_right, capPt]

/-- A null set of the chart is not seen on the cap. -/
theorem ae_capPt (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hF : CapFn x₀ d r η F)
    (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2) {P : E3 → Prop} (hP : ∀ᵐ ζ, P ζ) :
    ∀ᵐ y, F y ≠ 0 → P (capPt O x₀ d ((1 + d) * r - η) h y) := by
  set N := {ζ | ¬ P ζ}
  have hF' : CapFn x₀ d r η fun z => |F z| :=
    ⟨hF.1.abs, by obtain ⟨m, hm⟩ := hF.2.1; exact ⟨m, fun z => by rw [abs_abs]; exact hm z⟩,
      fun z hz => by simp [hF.2.2 z hz]⟩
  have h0 : (fun ζ => scaled h ((1 + d) * r - η) (framed O x₀ d fun z => |F z|) ζ *
      N.indicator (fun _ => (1 : ℝ)) ζ) =ᵐ[volume] fun _ => 0 := by
    filter_upwards [hP] with ζ hζ
    rw [indicator_of_notMem (by simpa [N] using hζ), mul_zero]
  have h1 := integrable_cap_chart hh hρ₁ hF' hlens ((integrable_zero _ _ _).congr h0.symm)
  have h2 := integral_cap_chart hh hρ₁ hF' hlens (N.indicator fun _ => (1 : ℝ))
  rw [integral_congr_ae h0, integral_zero, mul_zero, integral_eq_zero_iff_of_nonneg
    (fun y => mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)) h1] at h2
  filter_upwards [h2] with y hy hFy
  by_contra hc
  simp only [Pi.zero_apply] at hy
  rw [indicator_of_mem (by simpa [N] using hc), mul_one] at hy
  exact (mul_pos (Real.exp_pos _) (abs_pos.2 hFy)).ne' hy

/-- **The form of a kernel on the cap is a form in the chart.** If `h e^{(D(z)-D(y))/h} E(z, y)` is
`k` in the chart, and `k` decays with constant `A`, the form of `E` is at most `2 C A h³ N_h`. -/
theorem integral_diff_kernel {lam a C A : ℝ} {k : E3 × E3 → ℝ} {E : E3 → E3 → ℝ}
    (hC : ∀ (k : E3 × E3 → ℝ) (A : ℝ), RateKernel a k A → ∀ u v : E3 → ℝ, Integrable u →
      MemLp u 2 → Integrable v → MemLp v 2 → Integrable (fun p : E3 × E3 => k p * (u p.1 * v p.2)) ∧
        |∫ p : E3 × E3, k p * (u p.1 * v p.2)| ≤ C * A * (halfNorm lam u + halfNorm lam v))
    (hk : RateKernel a k A) (hh : 0 < h) (hρ₁ : 0 < ρ₁) (hx : ‖x₀‖ = r) (hd : 0 ≤ d)
    (hF : CapFn x₀ d r η F) (hlens : ∀ z ∈ lensCap x₀ d r η, ρ₁ ≤ O (z + d • x₀) 2)
    (hE : ∀ z ∈ lensCap x₀ d r η, ∀ y ∈ lensCap x₀ d r η, z ≠ y →
      h * rexp ((capDepth x₀ d r η z - capDepth x₀ d r η y) / h) * E z y =
        k (capPt O x₀ d ((1 + d) * r - η) h z, capPt O x₀ d ((1 + d) * r - η) h y)) :
    (∀ᵐ z, F z ≠ 0 → Integrable fun y => E z y * F y) ∧
      Integrable (fun z => rexp (2 * capDepth x₀ d r η z / h) * F z * ∫ y, E z y * F y) ∧
      |∫ z, rexp (2 * capDepth x₀ d r η z / h) * F z * ∫ y, E z y * F y| ≤
        2 * C * A * h ^ 3 * capHalfNorm lam O x₀ d ((1 + d) * r - η) h F := by
  set c := (1 + d) * r - η with hc
  set D := capDepth x₀ d r η
  set X := capPt O x₀ d c h
  set u := scaled h c (framed O x₀ d F) with hu
  obtain ⟨hu1, hu2⟩ := scaled_cap_mem hF hh hρ₁ hx hd hlens c
  have hu1' : Integrable u := by simpa using hu1.re
  have hu2' : MemLp u 2 := by simpa using hu2.re
  obtain ⟨hi, hb⟩ := hC k A hk u u hu1' hu2' hu1' hu2'
  have hcap : ∀ z, F z ≠ 0 → z ∈ lensCap x₀ d r η := fun z hz => by
    by_contra h0; exact hz (hF.2.2 z h0)
  have hpt : ∀ z, F z ≠ 0 → (fun y => E z y * F y) =ᵐ[volume] fun y =>
      (h⁻¹ * rexp (-(D z / h))) * (rexp (D y / h) * F y * k (X z, X y)) := fun z hz => by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (measure_singleton z)] with y hy
    by_cases hFy : F y = 0
    · simp [hFy]
    · have hzy : z ≠ y := fun h0 => hy (by simp [h0])
      rw [← hE z (hcap z hz) y (hcap y hFy) hzy]
      have e1 : rexp (-(D z / h)) * rexp (D y / h) * rexp ((D z - D y) / h) = 1 := by
        rw [← Real.exp_add, ← Real.exp_add, Real.exp_eq_one_iff]; ring
      have hne := hh.ne'
      calc E z y * F y = (h⁻¹ * h) * 1 * (E z y * F y) := by rw [inv_mul_cancel₀ hne]; ring
        _ = _ := by rw [← e1]; ring
  have hin : ∀ᵐ ζ, u ζ ≠ 0 → Integrable fun ζ' => u ζ' * k (ζ, ζ') := by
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
  set H : E3 → ℝ := fun ζ => ∫ ζ', u ζ' * k (ζ, ζ') with hH
  have hS : ∀ z, rexp (2 * D z / h) * F z * ∫ y, E z y * F y =
      h * (rexp (D z / h) * F z * H (X z)) := fun z => by
    by_cases hz : F z = 0
    · simp [hz]
    · rw [integral_congr_ae (hpt z hz), integral_const_mul,
        integral_cap_chart hh hρ₁ hF hlens fun ζ' => k (X z, ζ')]
      have e2 : rexp (2 * D z / h) * rexp (-(D z / h)) = rexp (D z / h) := by
        rw [← Real.exp_add]; congr 1; ring
      have hne := hh.ne'
      calc _ = (rexp (2 * D z / h) * rexp (-(D z / h))) * (h⁻¹ * h) * h * F z * H (X z) := by ring
        _ = _ := by rw [e2, inv_mul_cancel₀ hne]; ring
  have huH : ∀ ζ, u ζ * H ζ = ∫ ζ', k (ζ, ζ') * (u ζ * u ζ') := fun ζ => by
    rw [hH, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ζ' => by ring)
  have huHi : Integrable fun ζ => u ζ * H ζ := by
    simp only [huH]; exact hi.integral_prod_left
  simp only [hS]
  refine ⟨?_, (integrable_cap_chart hh hρ₁ hF hlens huHi).const_mul h, ?_⟩
  · filter_upwards [ae_capPt hh hρ₁ hF hlens hin] with z hz hFz
    exact ((integrable_cap_chart hh hρ₁ hF hlens (hz hFz (hune z hFz))).const_mul _).congr
      (hpt z hFz).symm
  · rw [integral_const_mul, integral_cap_chart hh hρ₁ hF hlens H]
    change |h * (h ^ 2 * ∫ ζ, u ζ * H ζ)| ≤ _
    simp only [huH]
    rw [← integral_prod _ hi, ← mul_assoc, abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ h * h ^ 2 * (C * A * (halfNorm lam u + halfNorm lam u)) := by gcongr; exact hb
      _ = _ := by rw [hu, halfNorm_scaled]; ring

end Chart

/-! ## The assembly -/

section Main

variable {ρ d η : ℝ} {x₁ : E3}

theorem lensCap_mono {η' : ℝ} (h : η ≤ η') : lensCap x₁ d ρ η ⊆ lensCap x₁ d ρ η' :=
  fun _ hz => ⟨hz.1, by linarith [hz.2]⟩

/-- Thin lenses lie near the touching point. -/
theorem norm_sub_sq_lt_of_mem_lensCap (hd : 0 < d) (hx : ‖x₁‖ = ρ) (hη : η ≤ (1 + d) * ρ) {z : E3}
    (hz : z ∈ lensCap x₁ d ρ η) : ‖z - x₁‖ ^ 2 < 2 * (1 + d) * ρ * η / d := by
  have h1 : ((1 + d) * ρ - η) ^ 2 < ‖z + d • x₁‖ ^ 2 :=
    pow_lt_pow_left₀ hz.2 (by linarith) two_ne_zero
  have h2 : ‖z‖ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hz.1 2
  rw [norm_add_sq_real, inner_smul_right, norm_smul, hx, Real.norm_of_nonneg hd.le] at h1
  rw [norm_sub_sq_real, hx, lt_div_iff₀ hd]
  nlinarith [sq_nonneg η]

theorem exists_lensCap_subset_ball (hd : 0 < d) (hρ : 0 < ρ) (hx : ‖x₁‖ = ρ) {δ : ℝ}
    (hδ : 0 < δ) : ∃ η₀ > 0, ∀ η, η ≤ η₀ → lensCap x₁ d ρ η ⊆ ball x₁ δ := by
  refine ⟨min ((1 + d) * ρ) (δ ^ 2 * d / (2 * (1 + d) * ρ)), by positivity, fun η hη z hz => ?_⟩
  have h1 := norm_sub_sq_lt_of_mem_lensCap hd hx (hη.trans (min_le_left _ _)) hz
  have h2 := hη.trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h2
  rw [mem_ball_iff_norm]
  refine lt_of_pow_lt_pow_left₀ 2 hδ.le (h1.trans_le ?_)
  rw [div_le_iff₀ hd]
  linarith

/-- `exists_cutoff_symbol` gives a `SlopeCut`. -/
theorem slopeCut_of_gaussProfile {ε S : ℝ} {ψ g₁ g₂ g₃ : ℝ → ℝ}
    (H : GaussProfile ε (fun l => ψ l * Real.exp (-l ^ 2)) g₁ g₂ g₃) (hS : 0 < S)
    (he : ∀ l, ψ (-l) = ψ l) (hψ : ∀ l, 0 ≤ ψ l ∧ ψ l ≤ 1) (h0 : ∀ l, S ≤ |l| → ψ l = 0) :
    SlopeCut ψ S := by
  refine ⟨hS, ?_, he, hψ, h0⟩
  have hd : ∀ {f f' : ℝ → ℝ}, (∀ l, HasDerivAt f (f' l) l) → deriv f = f' := fun h =>
    funext fun l => (h l).deriv
  have h2 : ContDiff ℝ 1 g₁ := by
    rw [contDiff_one_iff_deriv, hd H.d₂]
    exact ⟨fun l => (H.d₂ l).differentiableAt,
      continuous_iff_continuousAt.2 fun l => (H.d₃ l).continuousAt⟩
  have h1 : ContDiff ℝ 2 fun l => ψ l * Real.exp (-l ^ 2) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv, hd H.d₁]
    exact ⟨fun l => (H.d₁ l).differentiableAt, by simp, h2⟩
  have h3 : ContDiff ℝ 2 fun l => ψ l * Real.exp (-l ^ 2) * Real.exp (l ^ 2) :=
    h1.mul (Real.contDiff_exp.comp (contDiff_id.pow 2))
  have h4 : (fun l => ψ l * Real.exp (-l ^ 2) * Real.exp (l ^ 2)) = ψ := funext fun l => by
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rwa [h4] at h3

/-- The Euclidean kernel is integrable against bounded functions on the cap. -/
theorem integrable_sheetKer_flat {S h m r : ℝ} {χ : ℝ → ℝ} {F : E3 → ℝ} (hχ : SlopeCut χ S)
    (hF : Measurable F) (hm : ∀ z, |F z| ≤ m) (hF0 : ∀ y, r < ‖y‖ → F y = 0) (z : E3) :
    Integrable fun y => sheetKer χ x₁ d h z (y - z) 1 * F y := by
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have h1 := ((integrable_ball_div_sq (r + ‖z‖)).const_mul m).comp_sub_right z
  refine h1.mono' ?_ (Eventually.of_forall fun y => ?_)
  · have := measurable_gaussCut hχ.smooth.continuous
    refine Measurable.aestronglyMeasurable ?_
    unfold sheetKer ThinCapDefs3D.slope
    exact (((this.comp (by fun_prop)).mul (by fun_prop)).mul measurable_const).mul hF
  · by_cases hy : r < ‖y‖
    · rw [hF0 y hy, mul_zero, norm_zero]
      exact mul_nonneg hm0 (div_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (sq_nonneg _))
    · have h2 : y - z ∈ Metric.closedBall (0 : E3) (r + ‖z‖) := by
        rw [mem_closedBall_zero_iff]; linarith [norm_sub_le y z, not_lt.1 hy]
      rw [indicator_of_mem h2, sheetKer, mul_one, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ (‖y - z‖ ^ 2)⁻¹), one_div, mul_comm m]
      have h3 := abs_gaussCut_le (fun l => (hχ.mem l).1) (fun l => (hχ.mem l).2)
        (slope x₁ d h z (y - z))
      have h4 := hm y
      calc _ ≤ 1 * (‖y - z‖ ^ 2)⁻¹ * m := by gcongr
        _ = _ := by ring

/-- The kernel of the Euclidean cap form is two sheets of `sheetKer`. -/
theorem capK_eq_sheetKer {S h : ℝ} {χ : ℝ → ℝ} (hχ : SlopeCut χ S) (z y : E3) :
    capK χ h (z + d • x₁) (y - z) = 2 * sheetKer χ x₁ d h z (y - z) 1 := by
  have h1 : ∀ l, gaussCut χ (-l) = gaussCut χ l := fun l => by
    rw [gaussCut, gaussCut, neg_sq, hχ.even]
  rw [capK, h1, sheetKer, ThinCapDefs3D.slope, div_div]; ring

/-- Splitting of a form, without integrability of the first part. -/
theorem half_le_integral_add {f g : E3 → ℝ} {a : ℝ} (hf : a ≤ ∫ z, f z)
    (hg : Integrable g) (hga : |∫ z, g z| ≤ a / 2) : a / 2 ≤ ∫ z, (f z + g z) := by
  by_cases hi : Integrable f
  · rw [integral_add hi hg]; linarith [(abs_le.1 hga).1]
  · have h1 : ¬ Integrable fun z => f z + g z := fun h0 => hi <|
      (h0.sub hg).congr (Eventually.of_forall fun z => by simp)
    rw [integral_undef hi] at hf
    rw [integral_undef h1]; linarith

/-- **`A6` from `A3` and `A4`**: coercivity of the cap form on every thin enough lens at `x₁`, for a
metric that is Euclidean to first order at `x₁`. -/
theorem lensCapCoercivity_of_pieces (h3 : A3Statement) (h4 : A4Statement) : A6Statement := by
  intro g ρ x₁ c₀ CM M K d hg hd hd1
  have hρ := hg.ρ_pos
  have hx := hg.norm_x₁
  obtain ⟨O, hO⟩ := exists_frame x₁
  rw [hx] at hO
  obtain ⟨S, cs, ε, χ, g₁, g₂, g₃, hS1, hcs, hχc, he, hχb, hχ0, H, hsym⟩ := exists_cutoff_symbol
  have hχ : SlopeCut χ (2 * S) := slopeCut_of_gaussProfile H (by positivity) he hχb hχ0
  obtain ⟨a, ha, hA4⟩ := h4
  obtain ⟨C₁, hC₁, hA1⟩ := a1 1 a one_pos ha
  obtain ⟨ψ, J, ρJ, CJ, hρJ, hCJ, hψ, hJ, hA3⟩ := h3 g ρ x₁ c₀ CM M K hg
  -- the Euclidean bound on one lens, with a constant for all thinner ones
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
  -- the size of the lens
  obtain ⟨ρ₀, hρ₀, hA4⟩ := hA4 ρ d (2 * S) 1 ρJ CJ x₁ O χ ψ hρ hx hd hd1 hO hχ hψ hρJ hCJ
    (κ / (8 * C₁)) (by positivity)
  obtain ⟨η₂, hη₂, hball⟩ := exists_lensCap_subset_ball hd hρ hx (lt_min hρ₀ hρJ)
  refine ⟨min η₁ η₂, lt_min hη₁0 hη₂, fun η ⟨hη, hη'⟩ => ?_⟩
  have hηη₁ : η < η₁ := hη'.trans_le (min_le_left _ _)
  have hηρ : η < ρ / 2 := hηη₁.trans hη₁ρ
  have hb := hball η (hη'.le.trans (min_le_right _ _))
  have hlens : ∀ z ∈ lensCap x₁ d ρ η, ρ₁ ≤ O (z + d • x₁) 2 := fun z hz =>
    hlens₁ z (lensCap_mono hηη₁.le hz)
  obtain ⟨h₁, hh₁, hA4⟩ := hA4 η hη (hb.trans (ball_subset_ball (min_le_left _ _)))
  obtain ⟨h₂, hh₂, hA3⟩ := hA3 χ (2 * S) d η hχ hd hd1 hη hηρ
    (hb.trans (ball_subset_ball (min_le_right _ _)))
  have hc : 0 ≤ (1 + d) * ρ - η := by linarith
  have hqη : (1 - d ^ 2) * ρ ^ 2 < ((1 + d) * ρ - η) ^ 2 :=
    hq.trans_le (pow_le_pow_left₀ hc1 (by linarith) 2)
  obtain ⟨cd, hcd, hdual⟩ := exists_hdual (lam := 1) one_pos hρ hx hd hc hqη hO
  set gap := ((1 + d) * ρ - η) ^ 2 - (ρ / 2 + d * ρ) ^ 2 with hgap
  have hgap0 : 0 < gap :=
    sub_pos.2 (pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero)
  -- the lower bound of the curved form
  have main : ∀ h ∈ Ioo 0 (min (min h₁ h₂) (min 1 (gap / (2 * S) ^ 2))), ∀ F, CapFn x₁ d ρ η F →
      κ / 2 * h ^ 3 * capHalfNorm 1 O x₁ d ((1 + d) * ρ - η) h F ≤
        capForm g (metricDeriv g) (ρ / 2) (2 * ρ) x₁ d ρ η (metricWeight g χ x₁ d) h F := by
    intro h ⟨hh, hh'⟩ F hF
    have hhl := hh'.trans_le (min_le_left _ _)
    have hhr := hh'.trans_le (min_le_right _ _)
    have hh1 : h ≤ 1 := hhr.le.trans (min_le_left _ _)
    have hcl : (ρ / 2 + d * ρ) ^ 2 + (2 * S) ^ 2 * h ≤ ((1 + d) * ρ - η) ^ 2 := by
      have h2 := hhr.le.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h2
      linarith
    obtain ⟨k, hk, hkE⟩ := hA4 h ⟨hh, hhl.trans_le (min_le_left _ _)⟩ J hJ
    rw [hA3 h ⟨hh, hhl.trans_le (min_le_right _ _)⟩ F hF]
    obtain ⟨m, hm⟩ := hF.2.1
    have hF0 : ∀ y, ρ < ‖y‖ → F y = 0 := fun y hy => hF.2.2 y fun h0 => absurd h0.1 (not_le.2 hy)
    set D := capDepth x₁ d ρ η
    set N := capHalfNorm 1 O x₁ d ((1 + d) * ρ - η) h F
    have hN : 0 ≤ N := capHalfNorm_nonneg _ _ _ _ _ _ _
    obtain ⟨hd1, hd2, hd3⟩ := integral_diff_kernel (lam := 1) hA1 hk hh hρ₁ hx hd.le hF hlens hkE
    have hflat : κ * h ^ 3 * N ≤ ∫ z, rexp (2 * D z / h) * F z *
        ∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * F y := by
      have k1 := hlow ((1 + d) * ρ - η) h hh hh1 F
        ⟨hF.1, hF.2.1, fun z hz => hF.2.2 z fun h0 => hz (lensCap_mono hηη₁.le h0)⟩
      have k2 := capForm_eq_kernel (R := 2 * ρ) (by positivity) (by linarith) hx hd.le
        (by positivity) hc hcl hh hχc (fun l => (hχb l).1) (fun l => (hχb l).2) hχ0 hF.2.2 hF.1 hm
      rw [capForm_euclid_of_le (W := fun h => capWeight χ x₁ d h) (by positivity) (by linarith) hx
        hd.le (by positivity) hc hcl (fun z _ w hw => capWeight_support hh hχ0 hw) hF.2.2] at k2
      simp only [capInner_eq hχc (fun l => (hχb l).1) (fun l => (hχb l).2) hF0 hF.1 hm] at k2
      have k3 : ∀ z, ∫ v, capK χ h (z + d • x₁) v * F (z + v) =
          ∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * F y := fun z => by
        rw [← integral_sub_right_eq_self _ z]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        simp only [capK_eq_sheetKer hχ, add_sub_cancel]
      simp only [k3] at k2
      rw [k2]
      calc κ * h ^ 3 * N = h⁻¹ * (κ * h ^ 4 * N) := by field_simp
        _ ≤ _ := by gcongr
    have hsplit : ∀ᵐ z, rexp (2 * D z / h) * F z *
        (∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y)) (J (z, y)) * F y) =
        rexp (2 * D z / h) * F z * (∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * F y) +
          2 * (rexp (2 * D z / h) * F z * ∫ y, (sheetKer χ x₁ d h z (ψ (z, y)) (J (z, y)) -
            sheetKer χ x₁ d h z (y - z) 1) * F y) := by
      filter_upwards [hd1] with z hz
      by_cases hFz : F z = 0
      · simp [hFz]
      · have i1 := (integrable_sheetKer_flat (x₁ := x₁) (d := d) (h := h) hχ hF.1 hm hF0
          z).const_mul 2
        have i2 := (hz hFz).const_mul 2
        have i3 : ∫ y, 2 * sheetKer χ x₁ d h z (ψ (z, y)) (J (z, y)) * F y =
            (∫ y, 2 * sheetKer χ x₁ d h z (y - z) 1 * F y) +
              2 * ∫ y, (sheetKer χ x₁ d h z (ψ (z, y)) (J (z, y)) -
                sheetKer χ x₁ d h z (y - z) 1) * F y := by
          rw [← integral_const_mul]
          rw [← integral_add (by simpa only [mul_assoc] using i1) i2]
          exact integral_congr_ae (Eventually.of_forall fun y => by ring)
        rw [i3]; ring
    rw [integral_congr_ae hsplit]
    have hfin := half_le_integral_add (a := κ * h ^ 3 * N) hflat
      (hd2.const_mul 2) (by
        rw [integral_const_mul, abs_mul, abs_two]
        calc _ ≤ 2 * (2 * C₁ * (κ / (8 * C₁)) * h ^ 3 * N) := by gcongr
          _ = _ := by field_simp; ring)
    linarith
  have hg0 : ∀ (z : E3) (w : Dir), c₀ ≤ g z w w := fun z w => by
    have := hg.lower z w
    rwa [mem_sphere_zero_iff_norm.1 w.2, one_pow, mul_one] at this
  have hc₀ := hg.c₀_pos
  refine ⟨2 * S / √c₀, 1 / √c₀, min (min h₁ h₂) (min 1 (gap / (2 * S) ^ 2)), cd * (κ / 2), 3,
    metricWeight g χ x₁ d, by positivity, by positivity, fun h z w => ?_, fun h hh z _ w hw => ?_,
    fun h hh F hFm hFb hF0 φ hφ hφc => ?_⟩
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
  · have hF : CapFn x₁ d ρ η F := ⟨hFm, hFb, hF0⟩
    have hh1 : h ≤ 1 := hh.2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have k1 := hdual h hh.1 hh1 F hF φ hφ hφc
    have k2 := main h hh F hF
    rw [pow_zero, mul_one] at k1
    have hh0 := hh.1
    set I := ∫ z, rexp (capDepth x₁ d ρ η z / h) * F z * φ z
    set P := (∫ z, φ z ^ 2) + ∫ z, ‖fderiv ℝ φ z‖ ^ 2
    have hP : 0 ≤ P := add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)
    calc _ = κ / 2 * h ^ 3 * (cd * I ^ 2) := by ring
      _ ≤ κ / 2 * h ^ 3 * (P * capHalfNorm 1 O x₁ d ((1 + d) * ρ - η) h F) := by gcongr
      _ = P * (κ / 2 * h ^ 3 * capHalfNorm 1 O x₁ d ((1 + d) * ρ - η) h F) := by ring
      _ ≤ _ := by gcongr

end Main

end MathlibExt.Analysis.Scattering.ThinCapCoercivity3D
