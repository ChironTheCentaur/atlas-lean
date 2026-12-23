/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3
public import MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D

/-!
# Conformal tensor tomography to the `AH92` gauge step (`AH79B` rung 2b)

**Status: CONDITIONAL** in the same named hypotheses as `LinearizedAnisoUniquenessFusion3D`
(the gap `LinDataToRayTransform` and the tensor-tomography step); nothing here asserts either.
This file converts the shape in which the conformal tensor-tomography piece (`AH84`) states its
conclusion into the shape the `AH92` wiring consumes, and specialises the `AH92` glue to the
conformally Euclidean background.

`AH84` (planned `tensor_tomography_2_conformal_3D`) works with the metric `g₀ = e^{2μ} δ` on a
domain `Ω` and delivers `f = ∇^s w = ½ (∂_i w_j + ∂_j w_i) - Γ^k_{ij} w_k` for a `C²` covector
field `w` (`confSymGrad μ w`). The `AH92` wiring (`TensorTomographyPotential`) wants
`f = L_V g₀` with `g₀ = adjugate ∘ A₀`. With the conductivity `A₀ = e^{μ} δ` (`confCond μ`,
`adjugate_confCond`) and `V = ½ e^{-2μ} w` (`fieldOfCovector`) the two agree
(`metricLie_adjugate_confCond`).

## Main definitions

* `CompactPotentialIn Ω w`: `w` is `C²` on `ℝ³` and vanishes off a compact subset of `Ω`.
  `AH84`'s base theorem gives `w = 0` on `∂Ω`; that `w` can be taken to vanish near `∂Ω`
  (so that its extension by zero is of this class) when `supp f` is compact in `Ω` is a
  promised addition of `AH84`, carried here inside the hypothesis.
* `ConformalTensorTomography μ Ω wclass RT`: every `f` with `RT f` is `confSymGrad μ w` on `Ω`
  for some `w` in `wclass`. This is the `AH84` conclusion shape.

## Main results

* `isGaugeField_fieldOfCovector`: for `μ` `C²`, `Ω` inside the open cube and `w` of class
  `CompactPotentialIn Ω`, the field `½ e^{-2μ} w` is an `AH79B` gauge field.
* `tensorTomographyPotential_of_conformal`: `ConformalTensorTomography μ Ω (CompactPotentialIn Ω)
  RT` gives `TensorTomographyPotential (adjugate ∘ confCond μ) Ω (AH79B gauge fields) RT`.
* `conformal_linearized_kernel_subset_gauge_3D`: **conditional** on the gap at `A₀ = e^{μ} δ`
  and on `ConformalTensorTomography`, every perturbation with vanishing linearized data is an
  `AH79B` gauge direction `gaugeDir V (confCond μ)` on `Ω`.
* `conformal_gauge_mem_ker_3D`: (unconditional) for bounded `C²` `μ`, every `AH79B` gauge
  direction at `confCond μ` has vanishing linearized data.

## Scope

* The background `e^{μ} δ` is conformally Euclidean, hence CTA in 3D: this is not a non-CTA
  result.
* Only the inclusion "kernel ⊆ gauge on `Ω`" is stated, and it rests on the open gap.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D

open MeasureTheory Filter Topology Real
open MathlibExt.LinearAlgebra.Matrix.AdjugateLinearizedMetric3
open MathlibExt.LinearAlgebra.Matrix.ConformalMetricLie3
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.LinearizedAnisoUniquenessFusion3D
open MathlibExt.Analysis.Scattering.LinearizedNonCTAAnisoCalderon3D
  (IsGaugeField gaugeDir hasDerivAt_dtnPairing_gaugeDir_eq_zero)

/-- A `C²` covector field on `ℝ³` vanishing off a compact subset of `Ω`. -/
def CompactPotentialIn (Ω : Set R3) (w : R3 → R3) : Prop :=
  ContDiff ℝ 2 w ∧ ∃ K ⊆ Ω, IsCompact K ∧ ∀ x, x ∉ K → w x = 0

/-- **The `AH84` conclusion shape.** Every symmetric 2-tensor field `f` with `RT f` equals
`∇^s w = ½ (∂_i w_j + ∂_j w_i) - Γ^k_{ij} w_k` (for `g₀ = e^{2μ} δ`) on `Ω`, for a covector
field `w` of class `wclass`. -/
def ConformalTensorTomography (μ : R3 → ℝ) (Ω : Set R3) (wclass : (R3 → R3) → Prop)
    (RT : (R3 → M3) → Prop) : Prop :=
  ∀ f, RT f → ∃ w, wclass w ∧ ∀ x ∈ Ω, f x = confSymGrad μ w x

theorem contDiff_fieldOfCovector {μ : R3 → ℝ} {w : R3 → R3} (hμ : ContDiff ℝ 2 μ)
    (hw : ContDiff ℝ 2 w) : ContDiff ℝ 2 (fieldOfCovector μ w) := by
  unfold fieldOfCovector
  have he : ContDiff ℝ 2 (fun x => Real.exp (-(2 * μ x))) := (contDiff_const.mul hμ).neg.exp
  exact (contDiff_const.mul he).smul hw

/-- `½ e^{-2μ} w` is an `AH79B` gauge field when `w` vanishes off a compact subset of `Ω` and
`Ω` lies in the open cube. -/
theorem isGaugeField_fieldOfCovector {L : ℝ} {μ : R3 → ℝ} {Ω : Set R3} {w : R3 → R3}
    (hμ : ContDiff ℝ 2 μ) (hΩ : ∀ x ∈ Ω, ∀ i : Fin 3, |x i| < L / 2)
    (hw : CompactPotentialIn Ω w) :
    ∃ K, IsGaugeField L (fieldOfCovector μ w) K := by
  obtain ⟨hwC, K, hKΩ, hK, hvan⟩ := hw
  exact ⟨K, contDiff_fieldOfCovector hμ hwC, hK, fun x hx => hΩ x (hKΩ hx),
    fun x hx => by simp [fieldOfCovector, hvan x hx]⟩

/-- **`AH84` shape ⇒ `AH92` shape.** -/
theorem tensorTomographyPotential_of_conformal {L : ℝ} {μ : R3 → ℝ} {Ω : Set R3}
    {RT : (R3 → M3) → Prop} (hμ : ContDiff ℝ 2 μ) (hΩ : ∀ x ∈ Ω, ∀ i : Fin 3, |x i| < L / 2)
    (htomo : ConformalTensorTomography μ Ω (CompactPotentialIn Ω) RT) :
    TensorTomographyPotential (fun z => Matrix.adjugate (confCond μ z)) Ω
      (fun V => ∃ K, IsGaugeField L V K) RT := by
  intro f hf
  obtain ⟨w, hw, hfw⟩ := htomo f hf
  refine ⟨fieldOfCovector μ w, isGaugeField_fieldOfCovector hμ hΩ hw, fun x hx => ?_⟩
  rw [hfw x hx, metricLie_adjugate_confCond ((hμ.differentiable (by norm_num)) x)
    ((hw.1.differentiable (by norm_num)) x)]

theorem confCond_apply (μ : R3 → ℝ) (x : R3) (i j : Fin 3) :
    confCond μ x i j = if i = j then Real.exp (μ x) else 0 := by
  simp [confCond, Matrix.one_apply]

theorem contDiff_confCond_apply {n : WithTop ℕ∞} {μ : R3 → ℝ} (hμ : ContDiff ℝ n μ)
    (i j : Fin 3) : ContDiff ℝ n (fun x => confCond μ x i j) := by
  simp only [confCond_apply]
  split_ifs
  · exact hμ.exp
  · exact contDiff_const

theorem det_confCond_ne_zero (μ : R3 → ℝ) (x : R3) : (confCond μ x).det ≠ 0 := by
  simp [confCond, (Real.exp_pos _).ne']

/-- `e^{μ} δ` is uniformly elliptic when `a ≤ μ ≤ b`. -/
theorem isAnisoElliptic_confCond {μ : R3 → ℝ} {a b : ℝ} (hab : ∀ x, a ≤ μ x ∧ μ x ≤ b) :
    IsAnisoElliptic (Real.exp a) (Real.exp b) (confCond μ) := by
  intro x
  have hq : ∀ v : Fin 3 → ℝ, dotProduct v ((confCond μ x).mulVec v) =
      Real.exp (μ x) * ∑ i : Fin 3, v i ^ 2 := fun v => by
    simp [confCond, Matrix.smul_mulVec, dotProduct, Finset.mul_sum, pow_two, mul_left_comm]
  have hs : ∀ v : Fin 3 → ℝ, 0 ≤ ∑ i : Fin 3, v i ^ 2 := fun v =>
    Finset.sum_nonneg fun i _ => sq_nonneg _
  refine ⟨?_, fun v => ?_⟩
  · simp [confCond, Matrix.IsSymm, Matrix.transpose_smul]
  · rw [hq]
    exact ⟨mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hab x).1) (hs v),
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hab x).2) (hs v)⟩

/-- **Gauge ⊆ kernel at the conformal background** (unconditional, from `AH79B`). -/
theorem conformal_gauge_mem_ker_3D {L : ℝ} (hL : 0 < L) {μ : R3 → ℝ} {a b : ℝ}
    (hμ : ContDiff ℝ 1 μ) (hab : ∀ x, a ≤ μ x ∧ μ x ≤ b) :
    GaugeInKernel L hL (confCond μ) (fun V => ∃ K, IsGaugeField L V K) :=
  gaugeInKernel_of_ah79b hL (Real.exp_pos a) (contDiff_confCond_apply hμ)
    (isAnisoElliptic_confCond hab)

/-- **Conditional kernel ⊆ gauge at `A₀ = e^{μ} δ` on `Ω`.** Given the gap at `confCond μ` and
the conformal tensor-tomography statement on `Ω` (with compactly supported potentials), a
perturbation in `Hclass` with vanishing linearized data equals an `AH79B` gauge direction on `Ω`. -/
theorem conformal_linearized_kernel_subset_gauge_3D {L : ℝ} {hL : 0 < L} {μ : R3 → ℝ}
    {Ω : Set R3} {Hclass : AnisoMatR 3 → Prop} {RT : (R3 → M3) → Prop}
    (hμ : ContDiff ℝ 2 μ) (hΩ : ∀ x ∈ Ω, ∀ i : Fin 3, |x i| < L / 2)
    (hgap : LinDataToRayTransform L hL (confCond μ) Hclass RT)
    (htomo : ConformalTensorTomography μ Ω (CompactPotentialIn Ω) RT)
    {H : AnisoMatR 3} (hH : Hclass H) (hdata : LinDtNVanishesAt L hL (confCond μ) H) :
    ∃ V : R3 → R3, (∃ K, IsGaugeField L V K) ∧ ∀ x ∈ Ω, H x = gaugeDir V (confCond μ) x := by
  have hd : ∀ x, ∀ i j, DifferentiableAt ℝ (fun z => confCond μ z i j) x := fun x i j =>
    ((contDiff_confCond_apply hμ i j).differentiable (by norm_num)) x
  obtain ⟨V, hVc, hVeq⟩ := linearized_aniso_kernel_subset_gauge_3D hgap
    (tensorTomographyPotential_of_conformal hμ hΩ htomo) (fun x _ => hd x)
    (fun x _ => det_confCond_ne_zero μ x) hH hdata
  obtain ⟨K, hK⟩ := hVc
  have hV : IsGaugeField L V K := by simpa using isGaugeField_neg hK
  refine ⟨V, ⟨K, hV⟩, fun x hx => ?_⟩
  rw [hVeq x hx, condGauge_eq_gaugeDir (hV.smooth.differentiable (by norm_num))]

end MathlibExt.Analysis.Scattering.ConformalTomographyGaugeBridge3D
