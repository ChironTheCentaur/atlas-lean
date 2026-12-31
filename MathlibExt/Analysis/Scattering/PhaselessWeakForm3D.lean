/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

/-!
# Distributional equation of the volume potential of a general source (3D)

Rung 2 of the separation lemma (`PhaselessSeparationStatement3D`). `helmholtz_volumeRaw_distributional`
(in `HelmholtzPDERadiation`) proves `∫ V(η u) (Δφ + k²φ) = -k² ∫_X η u φ` for sources of the form
`η u`. The same Fubini argument works for **any integrable** `s`:

  `∫ (∫ G_k(x - y) s(y) dy) (Δφ + k²φ)(x) dx = -∫ s φ`  for every `φ ∈ 𝓢(ℝ³, ℂ)`.

The proofs below are that file's argument with `η u` replaced by `s` and `volume.restrict X` by
`volume`; three private helpers of that file are re-proved here under new names.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace MathlibExt.Analysis.Scattering.PhaselessWeakForm3D

open MeasureTheory FourierTransform Metric Set Filter Topology _root_.InnerProductSpace Laplacian
open scoped ComplexConjugate ENNReal Pointwise RealInnerProductSpace SchwartzMap
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.HelmholtzPDERadiation

theorem integrableOn_inv_norm_ball_R3' :
    IntegrableOn (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹) (Metric.ball (0 : R3) 1) volume := by
  have hL2 : ∫⁻ z in Metric.ball (0 : R3) 1, ‖(4 * Real.pi * ‖z‖)⁻¹‖ₑ ^ (2 : ℝ) < ∞ := by
    have hsq : ∀ z : R3, ‖(4 * Real.pi * ‖z‖)⁻¹‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal ((4 * Real.pi) ^ 2)⁻¹ * ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) := fun z => by
      rw [ENNReal.rpow_two, ← ofReal_norm, Real.norm_of_nonneg (by positivity),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_inv, mul_pow, inv_pow, inv_pow]
    simp_rw [hsq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_inv_norm_sq_ball_R3 zero_lt_one]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hm : AEStronglyMeasurable (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹)
      ((volume : Measure R3).restrict (Metric.ball (0 : R3) 1)) :=
    (continuous_const.mul continuous_norm).measurable.inv.aestronglyMeasurable
  have hmem2 : MemLp (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹) 2
      ((volume : Measure R3).restrict (Metric.ball (0 : R3) 1)) := by
    rw [memLp_iff, eLpNorm_eq_eLpNorm' (by norm_num) (by norm_num) hm,
      eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hL2.ne
  have hfin : IsFiniteMeasure ((volume : Measure R3).restrict (Metric.ball (0 : R3) 1)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, volume_ball_R3 0 zero_le_one]
    exact ENNReal.ofReal_lt_top
  exact hmem2.integrable one_le_two


def schwTr (y : R3) (φ : 𝓢(R3, ℂ)) : 𝓢(R3, ℂ) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ
    (g := fun z : R3 => y + z)
    ((Function.HasTemperateGrowth.const y).add Function.HasTemperateGrowth.id)
    (isometry_add_left y).antilipschitzWith φ

theorem schwTr_apply (y : R3) (φ : 𝓢(R3, ℂ)) (z : R3) :
    schwTr y φ z = φ (y + z) := rfl

theorem schwTr_laplacian_apply (y : R3) (φ : 𝓢(R3, ℂ)) (z : R3) :
    Δ (schwTr y φ) z = Δ φ (y + z) := by
  rw [SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfun : (schwTr y φ : R3 → ℂ) = fun w => φ (y + w) := rfl
  rw [hfun, iteratedFDeriv_comp_add_left 2 y z]


/-- Fubini integrability of `(x, y) ↦ G_k(x - y) s(y) ψ(x)` for an integrable source `s`. -/
theorem integrable_potential_kernel_prod (k : ℝ) {s : R3 → ℂ} (hs : Integrable s)
    (ψ : 𝓢(R3, ℂ)) :
    Integrable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2) * s p.2 * ψ p.1)
      ((volume : Measure R3).prod (volume : Measure R3)) := by
  set μX : Measure R3 := (volume : Measure R3)
  have hρ_int : Integrable (fun y : R3 => s y) μX := hs
  let K : R3 × R3 → ℂ := fun p =>
    helmholtzGreen3D k (p.1 - p.2) * s p.2 * ψ p.1
  have hK_meas : AEStronglyMeasurable K ((volume : Measure R3).prod μX) := by
    have h1 : AEStronglyMeasurable (fun p : R3 × R3 => helmholtzGreen3D k (p.1 - p.2))
        ((volume : Measure R3).prod μX) :=
      ((measurable_helmholtzGreen3D k).comp
        (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : R3 × R3 => s p.2)
        ((volume : Measure R3).prod μX) :=
      hρ_int.aestronglyMeasurable.comp_snd
    have h3 : AEStronglyMeasurable (fun p : R3 × R3 => ψ p.1) ((volume : Measure R3).prod μX) :=
      (ψ.continuous.comp continuous_fst).aestronglyMeasurable
    exact (h1.mul h2).mul h3
  let C_ψ : ℝ := SchwartzMap.seminorm ℝ 0 0 ψ
  set M_ψ : ℝ := C_ψ * (∫ z in Metric.ball (0 : R3) 1, (4 * Real.pi * ‖z‖)⁻¹) +
      (4 * Real.pi)⁻¹ * (∫ x : R3, ‖ψ x‖)
  have hinner_bound : ∀ y : R3,
      Integrable (fun x : R3 => ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖) volume ∧
        ∫ x : R3, ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖ ≤ M_ψ := fun y => by
    have htrans_int : Integrable (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖) volume := by
      simpa only [schwTr_apply] using
        integrable_inv_norm_mul_schwartz (schwTr y ψ)
    have hshift : Integrable (fun x : R3 => ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖) volume := by
      have h1 := htrans_int.comp_sub_right y
      refine h1.congr (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [norm_helmholtzGreen3D, add_sub_cancel]
    refine ⟨hshift, ?_⟩
    have heq_shift : ∫ x : R3, ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖ =
        ∫ z : R3, (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖ := by
      rw [← integral_add_left_eq_self (fun z : R3 => (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖) (-y)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [norm_helmholtzGreen3D, show -y + x = x - y by abel, show y + (x - y) = x by abel]
    rw [heq_shift, ← integral_add_compl (s := Metric.ball (0 : R3) 1) measurableSet_ball htrans_int]
    have hpart1 : ∫ z in Metric.ball (0 : R3) 1, (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖ ≤
        C_ψ * ∫ z in Metric.ball (0 : R3) 1, (4 * Real.pi * ‖z‖)⁻¹ := by
      rw [← integral_const_mul]
      refine integral_mono_ae htrans_int.integrableOn
        (integrableOn_inv_norm_ball_R3'.const_mul C_ψ) ?_
      filter_upwards with z
      rw [mul_comm C_ψ]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψ (y + z)) (by positivity)
    have hpart2 : ∫ z in (Metric.ball (0 : R3) 1)ᶜ, (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖ ≤
        (4 * Real.pi)⁻¹ * ∫ x : R3, ‖ψ x‖ := by
      have hψ_tr : Integrable (fun z : R3 => ‖ψ (y + z)‖) volume :=
        ((ψ.integrable (μ := (volume : Measure R3))).norm).comp_add_left y
      calc ∫ z in (Metric.ball (0 : R3) 1)ᶜ, (4 * Real.pi * ‖z‖)⁻¹ * ‖ψ (y + z)‖
          ≤ ∫ z in (Metric.ball (0 : R3) 1)ᶜ, (4 * Real.pi)⁻¹ * ‖ψ (y + z)‖ := by
            refine integral_mono_ae htrans_int.integrableOn
              (hψ_tr.const_mul (4 * Real.pi)⁻¹).integrableOn ?_
            filter_upwards [ae_restrict_mem measurableSet_ball.compl] with z hz
            rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hz
            have hinv : (4 * Real.pi * ‖z‖)⁻¹ ≤ (4 * Real.pi)⁻¹ :=
              inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
            exact mul_le_mul_of_nonneg_right hinv (norm_nonneg _)
        _ ≤ ∫ z : R3, (4 * Real.pi)⁻¹ * ‖ψ (y + z)‖ :=
            setIntegral_le_integral (hψ_tr.const_mul (4 * Real.pi)⁻¹)
              (Eventually.of_forall fun _ => by positivity)
        _ = (4 * Real.pi)⁻¹ * ∫ z : R3, ‖ψ (y + z)‖ := integral_const_mul _ _
        _ = (4 * Real.pi)⁻¹ * ∫ x : R3, ‖ψ x‖ := by
            rw [integral_add_left_eq_self (fun x : R3 => ‖ψ x‖) y]
    exact add_le_add hpart1 hpart2
  rw [integrable_prod_iff' hK_meas]
  refine ⟨?_, ?_⟩
  · filter_upwards with y
    have h1 := ((hinner_bound y).1.const_mul ‖s y‖)
    have h1m : Measurable (fun x : R3 => helmholtzGreen3D k (x - y)) :=
      (measurable_helmholtzGreen3D k).comp (measurable_id.sub measurable_const)
    have hmeas_x : AEStronglyMeasurable (fun x : R3 => K (x, y)) volume := by
      dsimp only [K]
      exact (h1m.aestronglyMeasurable.mul
        (aestronglyMeasurable_const (b := s y))).mul
        ψ.continuous.aestronglyMeasurable
    refine h1.mono' hmeas_x ?_
    filter_upwards with x
    dsimp only [K]
    rw [norm_mul, norm_mul]
    linarith [show ‖helmholtzGreen3D k (x - y)‖ * ‖s y‖ * ‖ψ x‖ =
        ‖s y‖ * (‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖) by ring]
  · have hmeas_y : AEStronglyMeasurable (fun y : R3 => ∫ x : R3, ‖K (x, y)‖) μX :=
      hK_meas.norm.prod_swap.integral_prod_right'
    refine (hρ_int.norm.const_mul M_ψ).mono' hmeas_y ?_
    filter_upwards with y
    have hnorm_pull : (∫ x : R3, ‖K (x, y)‖) =
        ‖s y‖ * ∫ x : R3, ‖helmholtzGreen3D k (x - y)‖ * ‖ψ x‖ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [K]; rw [norm_mul, norm_mul]; ring
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _), hnorm_pull, mul_comm M_ψ]
    exact mul_le_mul_of_nonneg_left (hinner_bound y).2 (norm_nonneg _)

/-- **Distributional Helmholtz equation of the potential of an integrable source:**
`∫ (G_k * s)(Δφ + k²φ) = -∫ s φ` for every Schwartz `φ`. -/
theorem potential_distributional (k : ℝ) {s : R3 → ℂ} (hs : Integrable s) (φ : 𝓢(R3, ℂ)) :
    ∫ x : R3, (∫ y, helmholtzGreen3D k (x - y) * s y) * (Δ φ x + (k : ℂ) ^ 2 * φ x) =
      -∫ y, s y * φ y := by
  let μX : Measure R3 := (volume : Measure R3)
  let ψ : 𝓢(R3, ℂ) := Δ φ + ((k : ℂ) ^ 2) • φ
  have hψ_apply : ∀ x : R3, ψ x = Δ φ x + (k : ℂ) ^ 2 * φ x := fun x => by
    simp [ψ, smul_eq_mul]
  let K : R3 × R3 → ℂ := fun p =>
    helmholtzGreen3D k (p.1 - p.2) * s p.2 * ψ p.1
  have hK_int : Integrable K ((volume : Measure R3).prod μX) :=
    integrable_potential_kernel_prod k hs ψ
  have hK_eq_lhs : ∫ x : R3, (∫ y, helmholtzGreen3D k (x - y) * s y) *
      (Δ φ x + (k : ℂ) ^ 2 * φ x) = ∫ x : R3, ∫ y, K (x, y) ∂μX := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only [K]
    rw [← hψ_apply x, ← integral_mul_const]
  rw [hK_eq_lhs, integral_integral_swap hK_int]
  have hinner_eval : ∀ y : R3,
      ∫ x : R3, K (x, y) = -((s y) * φ y) := fun y => by
    have hpull : ∫ x : R3, K (x, y) =
        (s y) * ∫ x : R3, helmholtzGreen3D k (x - y) * ψ x := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only [K]; ring
    rw [hpull]
    have hshift : ∫ x : R3, helmholtzGreen3D k (x - y) * ψ x =
        ∫ z : R3, helmholtzGreen3D k z *
          (Δ (schwTr y φ) z + (k : ℂ) ^ 2 * schwTr y φ z) := by
      rw [← integral_add_left_eq_self (fun z : R3 => helmholtzGreen3D k z *
        (Δ (schwTr y φ) z + (k : ℂ) ^ 2 * schwTr y φ z)) (-y)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [schwTr_laplacian_apply, schwTr_apply,
        show -y + x = x - y by abel, show y + (x - y) = x by abel, hψ_apply x]
    rw [hshift, helmholtzGreen3D_distributional_fundamental_solution k (schwTr y φ),
      schwTr_apply, add_zero]
    ring
  simp_rw [hinner_eval, integral_neg]
  rfl


end MathlibExt.Analysis.Scattering.PhaselessWeakForm3D
