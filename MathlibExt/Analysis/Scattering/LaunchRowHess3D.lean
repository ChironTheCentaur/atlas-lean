/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.LaunchJacDeriv3D

/-!
# Row split of the Δ-Hessian error (K2B-4c, step 3, part x)

The derivative half of the shear determinant needs rows `1, 2` of the Δ-derivative of the Jacobian
error without `1/a`, like `LaunchRowSplit3D` did for the value:

* `box_hess_row_le`: for `i = 1, 2`,
  `|(boxU'' k h − frozenV'' k h)ᵢ| ≤ t (M₂ + M₃ t ‖Δ‖) ‖k‖ ‖h‖`.

(The frozen second derivative is a multiple of `e₀`; rows `1, 2` of the true one are
`t⁻¹ (D²ψ(z, z + D)(K, H))ᵢ` with `‖D‖ ≤ t‖Δ‖`, `‖K‖ ≤ t‖k‖`, `‖H‖ ≤ t‖h‖`.)
-/

@[expose] public section

noncomputable section

open Set

open MathlibExt.Analysis.Scattering.KernelToBox3D (diagLin diagLin_apply)
open MathlibExt.Analysis.Scattering.LaunchKernelFrozen3D (boxScaleA e0 e0_apply)
open MathlibExt.Analysis.Scattering.BoxModelOwnBend3D (bil bil_apply norm_bil_le abs_apply_le
  ownA₁ ownA₂ ownB)
open MathlibExt.Analysis.Scattering.LaunchJacDeriv3D (boxU'' boxU''_apply frozenV''
  frozenV''_apply norm_d2_sub_le)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace MathlibExt.Analysis.Scattering.LaunchRowHess3D

/-- **Row split of the Hessian error.** -/
theorem box_hess_row_le {ψ : E3 × E3 → E3} {z Δ : E3} {a t M₂ M₃ : ℝ} (ha : 0 < a)
    (ht : 0 < t) (hat : a * t ≤ 1)
    (hM₂ : ‖iteratedFDeriv ℝ 2 ψ (z, z)‖ ≤ M₂)
    (hψ : ∀ r ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ)))
    (hM₃ : ∀ r ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 3 ψ ((z, z) + r • ((0 : E3), diagLin (boxScaleA a t) Δ))‖ ≤ M₃)
    (k h : E3) (i : Fin 3) (hi : i ≠ 0) :
    |(boxU'' ψ z a t Δ k h - frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) k h) i| ≤
      t * (M₂ + M₃ * t * ‖Δ‖) * ‖k‖ * ‖h‖ := by
  set D := diagLin (boxScaleA a t) Δ with hDdef
  set K := diagLin (boxScaleA a t) k with hKdef
  set H := diagLin (boxScaleA a t) h with hHdef
  have hM₀ : 0 ≤ M₂ := (norm_nonneg _).trans hM₂
  have hM₃0 : 0 ≤ M₃ := (norm_nonneg _).trans (hM₃ 0 ⟨le_rfl, zero_le_one⟩)
  have hs : ∀ i, |boxScaleA a t i| ≤ t := by
    intro i
    fin_cases i <;>
      simp [boxScaleA, abs_of_pos ht, abs_of_pos (by positivity : 0 < a * t ^ 2)]
    nlinarith
  have hD : ‖D‖ ≤ t * ‖Δ‖ := BoxCurveTaylor3D.norm_diagLin_le hs Δ
  have hK : ‖K‖ ≤ t * ‖k‖ := BoxCurveTaylor3D.norm_diagLin_le hs k
  have hH : ‖H‖ ≤ t * ‖h‖ := BoxCurveTaylor3D.norm_diagLin_le hs h
  set R₂ := fderiv ℝ (fderiv ℝ ψ) (z, z + D) - fderiv ℝ (fderiv ℝ ψ) (z, z) with hR₂
  have hR₂n : ‖R₂‖ ≤ M₃ * ‖D‖ := norm_d2_sub_le hψ hM₃
  have hsi : boxScaleA a t i = t := by
    fin_cases i
    · exact absurd rfl hi
    · simp [boxScaleA]
    · simp [boxScaleA]
  have he0 : e0 i = 0 := by
    fin_cases i
    · exact absurd rfl hi
    · simp [e0_apply]
    · simp [e0_apply]
  have hsplit : fderiv ℝ (fderiv ℝ ψ) (z, z + D) ((0 : E3), K) ((0 : E3), H) =
      bil ψ z K H + R₂ ((0 : E3), K) ((0 : E3), H) := by
    simp [R₂, bil_apply]
  have hcomp : (boxU'' ψ z a t Δ k h -
      frozenV'' (ownA₁ a ψ z) (ownA₂ a ψ z) (ownB a ψ z) k h) i =
      t⁻¹ * ((bil ψ z K H) i + (R₂ ((0 : E3), K) ((0 : E3), H)) i) := by
    rw [boxU''_apply, frozenV''_apply, ← hDdef, ← hKdef, ← hHdef, hsplit]
    simp only [PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, diagLin_apply, PiLp.add_apply,
      hsi, he0, smul_eq_mul, mul_zero, neg_zero, sub_zero]
  have hLKH : ‖bil ψ z K H‖ ≤ M₂ * (t * ‖k‖) * (t * ‖h‖) :=
    ((norm_bil_le ψ z K H).trans (by gcongr)).trans (by gcongr)
  have hRKH : ‖R₂ ((0 : E3), K) ((0 : E3), H)‖ ≤ (M₃ * (t * ‖Δ‖)) * (t * ‖k‖) * (t * ‖h‖) := by
    calc _ ≤ ‖R₂ ((0 : E3), K)‖ * ‖((0 : E3), H)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖R₂‖ * ‖((0 : E3), K)‖) * ‖((0 : E3), H)‖ := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ = ‖R₂‖ * ‖K‖ * ‖H‖ := by simp [Prod.norm_def]
      _ ≤ (M₃ * (t * ‖Δ‖)) * (t * ‖k‖) * (t * ‖h‖) := by
          gcongr; exact hR₂n.trans (by gcongr)
  rw [hcomp, abs_mul, abs_inv, abs_of_pos ht]
  have h1 := (abs_apply_le (bil ψ z K H) i).trans hLKH
  have h2 := (abs_apply_le (R₂ ((0 : E3), K) ((0 : E3), H)) i).trans hRKH
  have h3 := abs_add_le ((bil ψ z K H) i) ((R₂ ((0 : E3), K) ((0 : E3), H)) i)
  rw [inv_mul_le_iff₀ ht]
  have hn : 0 ≤ ‖Δ‖ := norm_nonneg _
  have hnk : 0 ≤ ‖k‖ := norm_nonneg _
  have hnh : 0 ≤ ‖h‖ := norm_nonneg _
  have e : t * (t * (M₂ + M₃ * t * ‖Δ‖) * ‖k‖ * ‖h‖) =
      M₂ * (t * ‖k‖) * (t * ‖h‖) + (M₃ * (t * ‖Δ‖)) * (t * ‖k‖) * (t * ‖h‖) := by ring
  rw [e]
  linarith

end MathlibExt.Analysis.Scattering.LaunchRowHess3D
