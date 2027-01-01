/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchShearDet3D
public import MathlibExt.Analysis.Scattering.LaunchRowSplit3D

/-!
# The sharp box determinant (K2B-4c, step 3, part w)

`LaunchShearDet3D.abs_det_boxJac_sub_one_le` fed with the box numbers:
`ε₀ = t (4 M₂ ‖Δ‖ + M₃/a ‖Δ‖²)` (every entry, `box_model_fderiv_le`),
`ε₁ = t (M₂ ‖Δ‖ + M₃ t ‖Δ‖²)` (rows `1, 2`, `LaunchRowSplit3D.box_model_fderiv_row_le`),
`γ = 2K ‖Δ‖` (the shear vector, `K = |A₁| + 2|B| + |A₂|`).

* `box_det_sub_le_sharp`: `|det ∂_yψ(z, z + diag(s)Δ) − 1| ≤ 3φ + 6φ² + 6φ³`,
  `φ = ε₀ + 4K‖Δ‖ ε₁`. At `‖Δ‖ ≤ t^{−2/5}` (with `a, M₂, M₃, K` fixed) `φ = O(t^{1/5})`, where the
  crude `box_det_sub_le` has `18 (1 + 2K‖Δ‖)² ε₀ = O(t^{−1/5})`.
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (ownA₁ ownA₂ ownB bendPol
  box_model_fderiv_le fderiv_bendQ_apply)
open MathlibExt.Analysis.Scattering.LaunchDensCompare3D (boxJacMat modelMat dY det_boxJacMat)
open MathlibExt.Analysis.Scattering.LaunchRowSplit3D (box_model_fderiv_row_le)
open MathlibExt.Analysis.Scattering.LaunchShearDet3D (modelG abs_det_boxJac_sub_one_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchShearBox3D

theorem abs_modelG_le (a₁ a₂ b : ℝ) (Δ : E3) (j : Fin 3) (hj : j ≠ 0) :
    |modelG a₁ a₂ b Δ j| ≤ 2 * (|a₁| + 2 * |b| + |a₂|) * ‖Δ‖ := by
  have h1 := BoxModelOwnBend3D.abs_apply_le Δ 1
  have h2 := BoxModelOwnBend3D.abs_apply_le Δ 2
  have A1 := abs_nonneg a₁; have A2 := abs_nonneg a₂; have Bb := abs_nonneg b
  fin_cases j
  · exact absurd rfl hj
  · simp only [modelG, bendPol]
    simp only [Fin.isValue, Fin.mk_one, PiLp.single_eq_same, mul_one, ne_eq, Fin.reduceEq,
      not_false_eq_true, PiLp.single_eq_of_ne, mul_zero, zero_add, add_zero, ge_iff_le]
    calc |2 * a₁ * Δ 1 + 2 * b * Δ 2| ≤ |2 * a₁ * Δ 1| + |2 * b * Δ 2| := abs_add_le _ _
      _ = 2 * |a₁| * |Δ 1| + 2 * |b| * |Δ 2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ 2 * |a₁| * ‖Δ‖ + 2 * |b| * ‖Δ‖ := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg Δ]
  · simp only [modelG, bendPol]
    simp only [Fin.isValue, Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_false_eq_true,
      PiLp.single_eq_of_ne, mul_zero, PiLp.single_eq_same, mul_one, add_zero, zero_add, ge_iff_le]
    calc |2 * b * Δ 1 + 2 * a₂ * Δ 2| ≤ |2 * b * Δ 1| + |2 * a₂ * Δ 2| := abs_add_le _ _
      _ = 2 * |b| * |Δ 1| + 2 * |a₂| * |Δ 2| := by
          rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_two]
      _ ≤ 2 * |b| * ‖Δ‖ + 2 * |a₂| * ‖Δ‖ := by gcongr
      _ ≤ _ := by nlinarith [norm_nonneg Δ]

/-- **Sharp box determinant.** -/
theorem box_det_sub_le_sharp {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hψ1 : ∀ v : E3, fderiv ℝ ψ (z, z) ((0 : E3), v) = v)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃) :
    let K := |ownA₁ a ψ z| + 2 * |ownB a ψ z| + |ownA₂ a ψ z|
    let ε₀ := t * (4 * M₂ * ‖Δ‖ + M₃ / a * ‖Δ‖ ^ 2)
    let ε₁ := t * (M₂ * ‖Δ‖ + M₃ * t * ‖Δ‖ ^ 2)
    let φ := ε₀ + 2 * (2 * K * ‖Δ‖) * ε₁
    |LinearMap.det (dY ψ (z, z + diagLin (boxScaleA a t) Δ) : E3 →ₗ[ℝ] E3) - 1| ≤
      3 * φ + 6 * φ ^ 2 + 6 * φ ^ 3 := by
  intro K ε₀ ε₁ φ
  set A := boxJacMat ψ z a t Δ
  set B := modelMat (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ
  have hAB : ∀ i j, |(A - B) i j| ≤ ε₀ := by
    intro i j
    have h := box_model_fderiv_le ha ht hat hψ1 hM₂ hψ hM₃ (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one, mul_one, fderiv_bendQ_apply] at h
    have hc := PiLp.norm_apply_le (diagLin (fun i => (boxScaleA a t i)⁻¹)
        (fderiv ℝ ψ (z, z + diagLin (boxScaleA a t) Δ)
          ((0 : E3), diagLin (boxScaleA a t) (EuclideanSpace.single j 1))) -
        (EuclideanSpace.single j 1 -
          bendPol (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ (EuclideanSpace.single j 1) • e0)) i
    rw [Real.norm_eq_abs] at hc
    simpa [A, B, boxJacMat, modelMat] using hc.trans h
  have hAB₁ : ∀ i j, i ≠ 0 → |(A - B) i j| ≤ ε₁ := by
    intro i j hi
    have h := box_model_fderiv_row_le ha ht hat hψ1 hM₂ hψ hM₃ (EuclideanSpace.single j 1) i hi
    rw [PiLp.norm_single, norm_one, mul_one, fderiv_bendQ_apply] at h
    simpa [A, B, boxJacMat, modelMat] using h
  have hg1 := abs_modelG_le (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ 1 (by decide)
  have hg2 := abs_modelG_le (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) Δ 2 (by decide)
  have h := abs_det_boxJac_sub_one_le ψ z a t Δ (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z)
    hAB hAB₁ hg1 hg2
  rwa [det_boxJacMat ψ z ha ht] at h

end MathlibExt.Analysis.Scattering.LaunchShearBox3D
