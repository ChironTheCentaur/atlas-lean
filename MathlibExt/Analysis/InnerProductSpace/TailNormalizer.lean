/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

/-!
# The tail normalizer `D = (1 + U U*)^{-1/2}` (RC1 positive tail, piece PT2a)

For a bounded operator `U : Y →L[ℂ] X` between complex Hilbert spaces, `tailNorm U` is
`(1 + U U*)^{-1/2}` and `tailNormInv U` is `(1 + U U*)^{1/2}`, both by the continuous functional
calculus of the self-adjoint `U U*`. This is the normalization `D_*` of arXiv 2612.17170v3, §3,
"The positive tail and the inverse". Facts proved:

* `tailNorm_mul_tailNormInv`, `tailNormInv_mul_tailNorm`: `D D⁻¹ = 1 = D⁻¹ D`;
* `tailNorm_mul_tailSq_mul`: `D (U U*) D = 1 - D²`;
* `norm_tailNorm_le`, `norm_tailNorm_comp_le`, `norm_adjoint_comp_tailNorm_le`: `D`, `D U`, `U* D`
  are contractions;
* `norm_one_sub_tailNorm_apply_le`: `‖(1 - D) y‖ ≤ ‖U* y‖`, from `(1 - (1+t)^{-1/2})² ≤ t` on
  `t ≥ 0`. This replaces the paper's use of the spectral subspace of `1 - D_*` above `δ`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.InnerProductSpace.TailNormalizer

open ContinuousLinearMap
open scoped _root_.InnerProductSpace

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]

/-- `U U*`. -/
noncomputable abbrev tailSq (U : Y →L[ℂ] X) : X →L[ℂ] X := U ∘L adjoint U

theorem tailSq_nonneg (U : Y →L[ℂ] X) : 0 ≤ tailSq U :=
  nonneg_iff_isPositive.mpr (isPositive_self_comp_adjoint U)

theorem tailSq_isSelfAdjoint (U : Y →L[ℂ] X) : IsSelfAdjoint (tailSq U) :=
  (tailSq_nonneg U).isSelfAdjoint

theorem spectrum_tailSq_nonneg (U : Y →L[ℂ] X) : ∀ t ∈ spectrum ℝ (tailSq U), 0 ≤ t :=
  fun _ ht => spectrum_nonneg_of_nonneg (tailSq_nonneg U) ht

/-- `D = (1 + U U*)^{-1/2}`. -/
noncomputable def tailNorm (U : Y →L[ℂ] X) : X →L[ℂ] X :=
  cfc (fun t : ℝ => (1 + t) ^ (-(1 / 2 : ℝ))) (tailSq U)

/-- `D⁻¹ = (1 + U U*)^{1/2}`. -/
noncomputable def tailNormInv (U : Y →L[ℂ] X) : X →L[ℂ] X :=
  cfc (fun t : ℝ => (1 + t) ^ (1 / 2 : ℝ)) (tailSq U)

private theorem cont_rpow_on (U : Y →L[ℂ] X) (s : ℝ) :
    ContinuousOn (fun t : ℝ => (1 + t) ^ s) (spectrum ℝ (tailSq U)) := by
  refine ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl ?_
  have := spectrum_tailSq_nonneg U t ht; linarith

theorem tailNorm_isSelfAdjoint (U : Y →L[ℂ] X) : IsSelfAdjoint (tailNorm U) :=
  cfc_predicate _ _

theorem tailNorm_mul_tailNormInv (U : Y →L[ℂ] X) : tailNorm U * tailNormInv U = 1 := by
  have hsa := tailSq_isSelfAdjoint U
  rw [tailNorm, tailNormInv, ← cfc_mul _ _ _ (cont_rpow_on U _) (cont_rpow_on U _)]
  rw [← cfc_one ℝ (tailSq U)]
  refine cfc_congr fun t ht => ?_
  have h1 : 0 < 1 + t := by have := spectrum_tailSq_nonneg U t ht; linarith
  simp only [← Real.rpow_add h1]; norm_num

theorem tailNormInv_mul_tailNorm (U : Y →L[ℂ] X) : tailNormInv U * tailNorm U = 1 := by
  have hsa := tailSq_isSelfAdjoint U
  rw [tailNorm, tailNormInv, ← cfc_mul _ _ _ (cont_rpow_on U _) (cont_rpow_on U _)]
  rw [← cfc_one ℝ (tailSq U)]
  refine cfc_congr fun t ht => ?_
  have h1 : 0 < 1 + t := by have := spectrum_tailSq_nonneg U t ht; linarith
  simp only [← Real.rpow_add h1]; norm_num

/-- `D (U U*) D = 1 - D²`. -/
theorem tailNorm_mul_tailSq_mul (U : Y →L[ℂ] X) :
    tailNorm U * tailSq U * tailNorm U = 1 - tailNorm U * tailNorm U := by
  have hsa := tailSq_isSelfAdjoint U
  have hid : tailSq U = cfc (fun t : ℝ => t) (tailSq U) :=
    (cfc_id' ℝ (tailSq U) (tailSq_isSelfAdjoint U)).symm
  conv_lhs => rw [hid]
  rw [tailNorm, ← cfc_mul _ _ _ (cont_rpow_on U _) (by fun_prop),
    ← cfc_mul _ _ _ (by exact (cont_rpow_on U _).mul (by fun_prop)) (cont_rpow_on U _),
    ← cfc_mul _ _ _ (cont_rpow_on U _) (cont_rpow_on U _), ← cfc_one ℝ (tailSq U),
    ← cfc_sub _ _ _ (by fun_prop) (by exact (cont_rpow_on U _).mul (cont_rpow_on U _))]
  refine cfc_congr fun t ht => ?_
  have h1 : 0 < 1 + t := by have := spectrum_tailSq_nonneg U t ht; linarith
  have hsq : (1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ)) = (1 + t)⁻¹ := by
    rw [← Real.rpow_add h1]; norm_num [Real.rpow_neg_one]
  simp only [Pi.one_apply]
  calc (1 + t) ^ (-(1 / 2 : ℝ)) * t * (1 + t) ^ (-(1 / 2 : ℝ))
      = t * ((1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ))) := by ring
    _ = 1 - (1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ)) := by
      rw [hsq]; field_simp; ring

theorem norm_tailNorm_le (U : Y →L[ℂ] X) : ‖tailNorm U‖ ≤ 1 := by
  rw [tailNorm]
  refine norm_cfc_le zero_le_one fun t ht => ?_
  have h0 := spectrum_tailSq_nonneg U t ht
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)

theorem norm_one_sub_tailNorm_sq_le (U : Y →L[ℂ] X) :
    ‖1 - tailNorm U * tailNorm U‖ ≤ 1 := by
  have hsa := tailSq_isSelfAdjoint U
  rw [tailNorm, ← cfc_mul _ _ _ (cont_rpow_on U _) (cont_rpow_on U _), ← cfc_one ℝ (tailSq U),
    ← cfc_sub _ _ _ (by fun_prop) (by exact (cont_rpow_on U _).mul (cont_rpow_on U _))]
  refine norm_cfc_le zero_le_one fun t ht => ?_
  have h0 := spectrum_tailSq_nonneg U t ht
  have h1 : 0 < 1 + t := by linarith
  have hsq : (1 + t) ^ (-(1 / 2 : ℝ)) * (1 + t) ^ (-(1 / 2 : ℝ)) = (1 + t)⁻¹ := by
    rw [← Real.rpow_add h1]; norm_num [Real.rpow_neg_one]
  simp only [Pi.one_apply, hsq]
  have hi : (1 + t)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hi0 : 0 ≤ (1 + t)⁻¹ := by positivity
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

theorem norm_adjoint_comp_tailNorm_le (U : Y →L[ℂ] X) : ‖adjoint U ∘L tailNorm U‖ ≤ 1 := by
  set A := adjoint U ∘L tailNorm U
  have hD : adjoint (tailNorm U) = tailNorm U :=
    (ContinuousLinearMap.isSelfAdjoint_iff').mp (tailNorm_isSelfAdjoint U)
  have hAA : adjoint A ∘L A = 1 - tailNorm U * tailNorm U := by
    rw [← tailNorm_mul_tailSq_mul]
    simp only [A, adjoint_comp, adjoint_adjoint, hD, ContinuousLinearMap.mul_def, tailSq]
    rfl
  have h := norm_adjoint_comp_self A
  rw [hAA] at h
  have h1 := norm_one_sub_tailNorm_sq_le U
  nlinarith [norm_nonneg A]

theorem norm_tailNorm_comp_le (U : Y →L[ℂ] X) : ‖tailNorm U ∘L U‖ ≤ 1 := by
  have hD : adjoint (tailNorm U) = tailNorm U :=
    (ContinuousLinearMap.isSelfAdjoint_iff').mp (tailNorm_isSelfAdjoint U)
  have := norm_adjoint_comp_tailNorm_le U
  rwa [← hD, ← adjoint_comp, LinearIsometryEquiv.norm_map] at this

/-- `‖(1 - D) y‖ ≤ ‖U* y‖`. -/
theorem norm_one_sub_tailNorm_apply_le (U : Y →L[ℂ] X) (y : X) :
    ‖(1 - tailNorm U) y‖ ≤ ‖adjoint U y‖ := by
  have hsa := tailSq_isSelfAdjoint U
  set G := 1 - tailNorm U with hG
  have hGsa : IsSelfAdjoint G := (IsSelfAdjoint.one (X →L[ℂ] X)).sub (tailNorm_isSelfAdjoint U)
  have hcont : ContinuousOn (fun t : ℝ => 1 - (1 + t) ^ (-(1 / 2 : ℝ)))
      (spectrum ℝ (tailSq U)) := continuousOn_const.sub (cont_rpow_on U _)
  have hGc : G = cfc (fun t : ℝ => 1 - (1 + t) ^ (-(1 / 2 : ℝ))) (tailSq U) := by
    rw [hG, tailNorm, ← cfc_one ℝ (tailSq U), ← cfc_sub _ _ _ (by fun_prop) (cont_rpow_on U _)]
    rfl
  have hle : G * G ≤ tailSq U := by
    have hid : tailSq U = cfc (fun t : ℝ => t) (tailSq U) :=
      (cfc_id' ℝ (tailSq U) hsa).symm
    rw [hGc, ← cfc_mul _ _ _ hcont hcont]
    conv_rhs => rw [hid]
    refine cfc_mono (fun t ht => ?_) (hcont.mul hcont) continuousOn_id
    have h0 := spectrum_tailSq_nonneg U t ht
    have h1 : 0 < 1 + t := by linarith
    have hf1 : (1 + t) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
    have hfinv : (1 + t) ^ (-(1:ℝ)) ≤ (1 + t) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [Real.rpow_neg_one] at hfinv
    have hinv : 1 - t ≤ (1 + t)⁻¹ := by
      rw [← one_div, le_div_iff₀ h1]; nlinarith
    change (1 - (1 + t) ^ (-(1 / 2 : ℝ))) * (1 - (1 + t) ^ (-(1 / 2 : ℝ))) ≤ t
    have hf0 : 0 ≤ (1 + t) ^ (-(1 / 2 : ℝ)) := by positivity
    calc (1 - (1 + t) ^ (-(1 / 2 : ℝ))) * (1 - (1 + t) ^ (-(1 / 2 : ℝ)))
        ≤ (1 - (1 + t) ^ (-(1 / 2 : ℝ))) * 1 :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ t := by linarith
  have hpos : (tailSq U - G * G).IsPositive := ContinuousLinearMap.le_def.mp hle
  have h := hpos.re_inner_nonneg_left y
  have hGD : adjoint G = G := (ContinuousLinearMap.isSelfAdjoint_iff').mp hGsa
  have e1 : RCLike.re ⟪(tailSq U) y, y⟫_ℂ = ‖adjoint U y‖ ^ 2 := by
    rw [tailSq, comp_apply, ← adjoint_inner_right, inner_self_eq_norm_sq]
  have e2 : RCLike.re ⟪(G * G) y, y⟫_ℂ = ‖G y‖ ^ 2 := by
    have : ⟪(G * G) y, y⟫_ℂ = ⟪G y, G y⟫_ℂ := by
      rw [mul_apply_eq_comp, ← adjoint_inner_right, hGD]
    rw [this, inner_self_eq_norm_sq]
  rw [sub_apply, inner_sub_left, map_sub, e1, e2, sub_nonneg] at h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

end MathlibExt.Analysis.InnerProductSpace.TailNormalizer
